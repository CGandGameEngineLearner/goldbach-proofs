import Mathlib
import Conjectures.Liuxiv.V1OrthogonalSingularSubspaceCount.Arith

namespace OSCount

open Module Finset
open scoped Classical

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V]

def Sing (Q : QuadraticForm K V) (U : Submodule K V) := ∀ u ∈ U, Q u = 0

abbrev bil (Q : QuadraticForm K V) : LinearMap.BilinForm K V := Q.polarBilin

noncomputable def weight (Q : QuadraticForm K V) (x : V) : ℤ :=
  (if Q x = 0 then (Fintype.card K : ℤ) else 0) - 1

lemma expand (Q : QuadraticForm K V) {U : Submodule K V} (hu : Sing Q U)
    (u x : V) (h : u ∈ U) :
    Q (u+x) = Q x + bil Q u x := by
  rw [QuadraticMap.map_add Q,hu u h,zero_add]
  rfl

lemma average (Q : QuadraticForm K V) {U : Submodule K V} (hu : Sing Q U)
    (x : V) :
    (∑ u : U, weight Q (↑u + x)) =
      (Fintype.card U : ℤ) * (if x ∈ (bil Q).orthogonal U then weight Q x else 0) := by
  by_cases hx : x ∈ (bil Q).orthogonal U
  · rw [if_pos hx]
    suffices h : ∀ u : U, weight Q (↑u+x) = weight Q x by
      simp only [h, sum_const, card_univ, nsmul_eq_mul]
    intro u
    unfold weight
    rw [expand Q hu _ _ u.property, hx u u.property, add_zero]
  rw [if_neg hx,mul_zero]
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx
  push Not at hx
  obtain ⟨v,hv,hne⟩ := hx
  let t : U := ⟨v,hv⟩
  have hz (u : U) : (∑ c : K, weight Q (↑(u + c • t) + x)) = 0 := by
    let a := -(Q x + bil Q u x) / bil Q v x
    have he (c : K) : Q (↑(u + c • t) + x) = 0 ↔ c = a := by
      rw [expand Q hu _ _ (u + c • t).property]
      change Q x + bil Q (↑u + c • v) x = 0 ↔ _
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      unfold a
      rw [eq_div_iff hne]
      constructor <;> intro h <;> linear_combination h
    simp only [weight,he,sum_sub_distrib]
    simp
  have hh (c : K) : (∑ u : U, weight Q (↑(u+c • t) + x)) = ∑ u : U, weight Q (↑u+x) :=
    Equiv.sum_comp (Equiv.addRight (c • t)) (fun u : U => weight Q (↑u + x))
  have hp : (Fintype.card K : ℤ) ≠ 0 := by positivity
  apply (mul_eq_zero.mp (show (Fintype.card K : ℤ) * (∑ u : U, weight Q (↑u+x)) = 0 from ?_)).resolve_left hp
  calc
    _ = ∑ c : K, ∑ u : U, weight Q (↑(u+c • t) + x) := by simp only [hh,sum_const,card_univ,nsmul_eq_mul]
    _ = 0 := by rw [sum_comm]; simp only [hz,sum_const_zero]

noncomputable def ort (Q : QuadraticForm K V) (U : Submodule K V) :=
  univ.filter fun x : V => x ∈ (bil Q).orthogonal U

noncomputable def cone (Q : QuadraticForm K V) (U : Submodule K V) :=
  (ort Q U).filter fun x => Q x = 0

lemma mass (Q : QuadraticForm K V) {U : Submodule K V} (hu : Sing Q U) :
    (Fintype.card K : ℤ) * (cone Q U).card - (ort Q U).card = ∑ x, weight Q x := by
  have hh (u : U) : (∑ x : V, weight Q (↑u + x)) = ∑ x : V, weight Q x :=
    Equiv.sum_comp (Equiv.addLeft (u : V)) (weight Q)
  have hp : (Fintype.card U : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  calc
    _ = ∑ x : V, ∑ u : U, weight Q (↑u + x) := by
      simp only [average Q hu, ← mul_sum, ← sum_filter]
      change _ = _ * ∑ x ∈ ort Q U, weight Q x
      simp only [weight,sum_sub_distrib, ← sum_filter,sum_const,nsmul_eq_mul,mul_one,cone]
      ring
    _ = _ := by rw [sum_comm]; simp [hh]

end OSCount
namespace OSCount

open Module Finset
open scoped Classical

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V]

noncomputable def pts (U : Submodule K V) := univ.filter fun x => x ∈ U

lemma cardpts (U : Submodule K V) :
    (pts U).card = Fintype.card K ^ finrank K U := by
  unfold pts
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := U)]

lemma in_cone (Q : QuadraticForm K V) {U : Submodule K V} (hu : Sing Q U) :
    pts U ⊆ cone Q U := by
  intro x hx
  have hx' : x ∈ U := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hu x hx'⟩
  intro y hy
  change Q (y+x) - Q y - Q x = 0
  rw [hu _ (U.add_mem hy hx'),hu _ hy,hu _ hx',sub_zero,sub_zero]

noncomputable def extra (Q : QuadraticForm K V) (U : Submodule K V) := cone Q U \ pts U

lemma cardx {Q : QuadraticForm K V} {U : Submodule K V} (hu : Sing Q U) :
    (extra Q U).card + (pts U).card = (cone Q U).card :=
  card_sdiff_add_card_eq_card (in_cone _ hu)

abbrev Space (K : Type) (n e : ℕ) := (Fin n → K) × (Fin n → K) × (Fin e → K)
variable {n e : ℕ} (A : QuadraticForm K (Fin e → K))

noncomputable def quad (A : QuadraticForm K (Fin e → K)) (n : ℕ) : QuadraticForm K (Space K n e) :=
  LinearMap.BilinMap.toQuadraticMap ((dotProductBilin K K).compl₁₂ (LinearMap.fst K _ _)
    ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _))) +
      A.comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))

lemma rad (ha : ∀ z, A z = 0 → z = 0) {U : Submodule K (Space K n e)}
    (hu : Sing (quad A n) U) :
    U ⊓ LinearMap.ker (bil (quad A n)) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro ⟨x,y,z⟩ ⟨hm,hk⟩
  have hz (a b : Fin n → K) : dotProduct x b + dotProduct a y = 0 := by
    have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hk) (a,b,0)
    change (dotProduct (x+a) (y+b) + A (z+0)) - (dotProduct x y + A z) -
      (dotProduct a b + A 0) = 0 at hh
    rw [add_dotProduct,dotProduct_add,dotProduct_add,add_zero,A.map_zero] at hh
    linear_combination hh
  have hx : x = 0 := by
    funext i
    simpa using hz 0 (Pi.single i 1)
  have hy : y = 0 := by
    funext i
    simpa using hz (Pi.single i 1) 0
  subst x y
  have he := hu _ hm
  change dotProduct (0 : Fin n → K) 0 + A z = 0 at he
  have := ha z (by simpa using he)
  subst z
  rfl

lemma cardort (ha : ∀ z, A z = 0 → z = 0)
    {U : Submodule K (Space K n e)} (hu : Sing (quad A n) U) :
    (ort (quad A n) U).card = Fintype.card K ^ (2*n+e-finrank K U) := by
  rw [show ort (quad A n) U = pts ((bil (quad A n)).orthogonal U) from rfl,cardpts]
  have hh := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := bil (quad A n)) U
  rw [rad A ha hu, finrank_bot, add_zero] at hh
  have hv : finrank K (Space K n e) = 2*n+e := by
    simp only [Space, finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  rw [hv] at hh
  congr 1
  omega

lemma standard (ha : ∀ z, A z = 0 → z = 0) (n : ℕ) :
    (∑ x, weight (quad A n) x) = (Fintype.card K : ℤ) * (Fintype.card K : ℤ)^n -
    (Fintype.card K : ℤ)^(n+e) := by
  let f : (Fin n → K) →ₗ[K] Space K n e := LinearMap.inl K _ _
  let T := LinearMap.range f
  have ht : Sing (quad A n) T := by
    rintro _ ⟨x,rfl⟩
    change dotProduct x 0 + A 0 = 0
    simp
  have hc : cone (quad A n) T = pts T := by
    apply Subset.antisymm _ (in_cone _ ht)
    rintro ⟨x,y,z⟩ h
    obtain ⟨ha',hz⟩ := mem_filter.mp h
    have hh := (mem_filter.mp ha').2
    have hy : y = 0 := by
      funext i
      let a : Fin n → K := Pi.single i 1
      have h := hh (f a) ⟨a,rfl⟩
      change (dotProduct (a+x) (0+y) + A (0+z)) - (dotProduct a 0 + A 0) -
        (dotProduct x y + A z) = 0 at h
      simp [a, add_dotProduct] at h
      simpa using h
    subst y
    change dotProduct x 0 + A z = 0 at hz
    have := ha _ (by simpa using hz : A z = 0)
    subst z
    exact mem_filter.mpr ⟨mem_univ _,⟨x,rfl⟩⟩
  have hd : finrank K T = n := by
    have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    unfold T
    rw [← (LinearEquiv.ofInjective f hi).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [← mass _ ht,hc,cardpts,cardort A ha ht,hd,show 2*n+e-n = n+e by omega]
  push_cast
  <;> rfl

lemma bound (ha : ∀ z, A z = 0 → z = 0) {U : Submodule K (Space K n e)}
    (hu : Sing (quad A n) U) :
    let d := finrank K U
    let q := Fintype.card K
    let x := (extra (quad A n) U).card
    d ≤ n ∧ (d = n → x = 0) ∧
    (d < n → x = (∑ i ∈ range (n-d), q^i) * (q^(n-d-1+e)+1) * (q^(d+1)-q^d)) := by
  apply arith Fintype.one_lt_card
  have hx := cardx hu
  have hh := mass _ hu
  rw [standard A ha,← hx,cardpts,cardort A ha hu] at hh
  push_cast at hh
  exact hh

end OSCount
namespace OSCount

open Module Finset
open scoped Classical

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V]

lemma extra_mem {Q : QuadraticForm K V} {U W : Submodule K V} (hw : Sing Q W) (hl : U ≤ W)
    {x : V} (hx : x ∈ W) (hx' : x ∉ U) : x ∈ extra Q U := by
  have he := in_cone Q hw (show x ∈ pts W from mem_filter.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨ho,hz⟩ := mem_filter.mp he
  have ho' := (mem_filter.mp ho).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun y hy => ho' y (hl hy)⟩,hz⟩,
    fun h => hx' (mem_filter.mp h).2⟩

lemma split_extra {Q : QuadraticForm K V} {U : Submodule K V} (hu : Sing Q U) {d : ℕ}
    (hd : finrank K U = d) :
    (extra Q U).card =
      Nat.card {W : Submodule K V // Sing Q W ∧ finrank K W = d+1 ∧ U ≤ W} *
      (Fintype.card K^(d+1) - Fintype.card K^d) := by
  letI : Finite (Submodule K V) := Finite.of_injective (fun S => (S : Set V))
    SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule K V)
  let t := univ.filter fun W : Submodule K V => Sing Q W ∧ finrank K W = d+1 ∧ U ≤ W
  let f := fun x : V => U ⊔ Submodule.span K {x}
  have hm : (extra Q U : Set V).MapsTo f t := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    have hx' : x ∉ U := fun h => h2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hp := (mem_filter.mp h3).2
    refine mem_filter.mpr ⟨mem_univ _,?_,(Submodule.finrank_sup_span_singleton hx').trans
      (by rw [hd]),le_sup_left⟩
    intro y hy
    obtain ⟨u,hU,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [expand Q hu _ _ hU,Q.map_smul,h4,map_smul,hp u hU,smul_zero,smul_zero,zero_add]
  have hc (W : Submodule K V) (hw : W ∈ t) :
      ((extra Q U).filter fun x => f x = W).card = Fintype.card K^(d+1) - Fintype.card K^d := by
    obtain ⟨hs,he,hl⟩ := (mem_filter.mp hw).2
    have heq : (extra Q U).filter (fun x => f x = W) = pts W \ pts U := by
      ext x
      rw [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hx,hxw⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_sdiff.mp hx).2⟩
        rw [← hxw]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · rintro ⟨hx,hx'⟩
        have h1 : x ∈ W := (mem_filter.mp hx).2
        have h2 : x ∉ U := fun h => hx' (mem_filter.mpr ⟨mem_univ _,h⟩)
        refine ⟨extra_mem hs hl h1 h2,Submodule.eq_of_le_of_finrank_eq
          (sup_le hl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1))) ?_⟩
        rw [Submodule.finrank_sup_span_singleton h2,hd,he]
    have hf : pts U ⊆ pts W := fun y hy => mem_filter.mpr ⟨mem_univ _,hl (mem_filter.mp hy).2⟩
    rw [heq,card_sdiff_of_subset hf,cardpts,cardpts,hd,he]
  rw [card_eq_sum_card_fiberwise hm, sum_congr rfl hc, sum_const, smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma ext_count {n e : ℕ} (A : QuadraticForm K (Fin e → K)) (ha : ∀ z, A z = 0 → z = 0)
    (d : ℕ) (hd : d < n) (U : Submodule K (Space K n e)) (hu : Sing (quad A n) U)
    (he : finrank K U = d) :
    Nat.card {W : Submodule K (Space K n e) // Sing (quad A n) W ∧ finrank K W = d+1 ∧ U ≤ W} =
      (∑ i ∈ Finset.range (n-d), Fintype.card K ^ i) * (Fintype.card K ^ (n-d-1+e) + 1) := by
  subst d
  have hpos := Nat.sub_pos_of_lt
    (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (Nat.lt_succ_self (finrank K U)))
  exact Nat.eq_of_mul_eq_mul_right hpos
    ((split_extra hu rfl).symm.trans ((bound A ha hu).2.2 hd))

end OSCount
