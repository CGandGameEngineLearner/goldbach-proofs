import Mathlib

namespace HallNil
open Finset
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
variable {T : Module.End k V} {m : ℕ}

private lemma normChain (h0 : T ^ (m+1) = 0) (l : V →ₗ[k] k) (v : V)
    (h : l ((T ^ m) v) = 1) :
    ∃ w : V, ∀ i : ℕ, l ((T ^ i) w) = if i = m then 1 else 0 := by
  have hz (i : ℕ) (hi : m < i) : T ^ i = 0 :=
    pow_eq_zero_of_le hi h0
  have aux : ∀ t ≤ m, ∃ w : V, ∀ i ≥ t, l ((T ^ i) w) = if i = m then 1 else 0 := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self =>
      refine ⟨v, fun i hi => ?_⟩
      by_cases e : i = m
      · simpa [e] using h
      · simp [e, hz i (by omega)]
    | of_succ t ht ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w - l ((T ^ t) w) • (T ^ (m-t)) w, fun i hi => ?_⟩
      rw [map_sub, map_smul, map_sub, map_smul, ← mul_apply_eq_comp, ← pow_add]
      rcases hi.eq_or_lt with e|e
      · subst i
        rw [show t + (m-t) = m by omega, hw m (by omega)]
        simp [show t ≠ m by omega]
      · rw [hw i e, hz (i+(m-t)) (by omega)]
        simp
  obtain ⟨w,hw⟩ := aux 0 (by omega)
  exact ⟨w,fun i => hw i (by omega)⟩

private lemma convShift (f : ℕ → k) (g : ℕ → V)
    (hf : f (m+1) = 0) (hg : g (m+1) = 0) :
    ∑ i ∈ range (m+1), f (i+1) • g (m-i) =
      ∑ i ∈ range (m+1), f i • g (m-i+1) := by
  rw [sum_range_succ, sum_range_succ' (fun i => f i • g (m-i+1))]
  simp only [hf, zero_smul, Nat.sub_zero, hg, smul_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [show m-(i+1)+1 = m-i by have := mem_range.mp hi; omega]

noncomputable def proj (T : Module.End k V) (m : ℕ) (l : V →ₗ[k] k) (v : V) : Module.End k V :=
  ∑ i ∈ range (m+1), (l.comp (T ^ i)).smulRight ((T ^ (m-i)) v)

noncomputable def hankel (T : Module.End k V) (m : ℕ) (l : V →ₗ[k] k) : LinearMap.BilinForm k V :=
  ∑ i ∈ range (m+1), (l.comp (T ^ i)).smulRight (l.comp (T ^ (m-i)))

private lemma projApp (l : V →ₗ[k] k) (v x : V) : proj T m l v x =
    ∑ i ∈ range (m+1), l ((T ^ i) x) • ((T ^ (m-i)) v) := by
  simp [proj,LinearMap.sum_apply]

private lemma hankelApp (l : V →ₗ[k] k) (x y : V) : hankel T m l x y =
    ∑ i ∈ range (m+1), l ((T ^ i) x) * l ((T ^ (m-i)) y) := by
  simp [hankel,LinearMap.sum_apply]

private lemma projT (h0 : T ^ (m+1) = 0) (l : V →ₗ[k] k) (v x : V) :
    proj T m l v (T x) = T (proj T m l v x) := by
  rw [projApp, projApp, map_sum]
  have e := convShift (m := m) (fun i => l ((T ^ i) x)) (fun i => (T ^ i) v)
    (by simp [h0]) (by simp [h0])
  simp only [map_smul]
  conv_rhs => simp only [← mul_apply_eq_comp, ← pow_succ']
  conv_lhs => simp only [← mul_apply_eq_comp, ← pow_succ]
  exact e

private lemma hankelT (h0 : T ^ (m+1) = 0) (l : V →ₗ[k] k) (x y : V) :
    hankel T m l (T x) y = hankel T m l x (T y) := by
  rw [hankelApp, hankelApp]
  have e := convShift (m := m) (fun i => l ((T ^ i) x)) (fun i => l ((T ^ i) y))
    (by simp [h0]) (by simp [h0])
  simp only [← mul_apply_eq_comp, ← pow_succ]
  exact e

private lemma hankelSymm (l : V →ₗ[k] k) : (hankel T m l).IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [hankelApp, hankelApp]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  simp only [Nat.add_sub_cancel, show m-(m-i)=i by have := mem_range.mp hi;omega, mul_comm]

private lemma projFix {l : V →ₗ[k] k} {v : V}
    (hv : ∀ i : ℕ, l ((T ^ i) v) = if i = m then 1 else 0) :
    proj T m l v v = v := by
  rw [projApp, sum_eq_single m]
  · simp [hv]
  · intro i _ hi
    simp [hv,hi]
  · simp

private lemma hankelRead {l : V →ₗ[k] k} {v : V}
    (hv : ∀ i : ℕ, l ((T ^ i) v) = if i = m then 1 else 0) (x : V) (j : ℕ) (hj : j ≤ m) :
    hankel T m l x ((T ^ j) v) = l ((T ^ j) x) := by
  rw [hankelApp, sum_eq_single j]
  · rw [← mul_apply_eq_comp, ← pow_add, hv]
    simp [Nat.sub_add_cancel hj]
  · intro i hi hne
    rw [← mul_apply_eq_comp, ← pow_add, hv]
    simp [show m-i+j ≠ m by have := mem_range.mp hi; omega]
  · simp [Nat.lt_succ_of_le hj]

private lemma assemble {l : V →ₗ[k] k} {v : V} (h0 : T ^ (m+1) = 0)
    (hv : ∀ i : ℕ, l ((T ^ i) v) = if i = m then 1 else 0)
    (Q : Module.End k V) (hQ : Q = 1 - proj T m l v)
    (U : Submodule k V) (hU : U = LinearMap.range Q)
    (hT : ∀ x ∈ U, T x ∈ U)
    (B : LinearMap.BilinForm k U) (bs : B.IsSymm) (bn : B.Nondegenerate)
    (bt : ∀ x y, B (T.restrict hT x) y = B x (T.restrict hT y)) :
    ∃ C : LinearMap.BilinForm k V, C.IsSymm ∧ C.Nondegenerate ∧ ∀ x y, C (T x) y = C x (T y) := by
  let q := Q.codRestrict U (fun x => hU.symm ▸ LinearMap.mem_range_self Q x)
  have hq (x : V) : q (T x) = T.restrict hT (q x) := by
    apply Subtype.ext
    change Q (T x) = T (Q x)
    simp [hQ,projT h0]
  have qv (j : ℕ) : q ((T ^ j) v) = 0 := by
    induction j with
    | zero =>
      apply Subtype.ext
      change Q ((T^0) v) = 0
      simp [hQ,projFix hv]
    | succ j ih => rw [pow_succ',mul_apply_eq_comp,hq,ih,map_zero]
  let C := hankel T m l + B.comp q q
  have hc (x y : V) : C x y = hankel T m l x y + B (q x) (q y) := rfl
  have cs : C.IsSymm := by
    refine ⟨fun x y => ?_⟩
    rw [hc, hc, (hankelSymm (T:=T) (m:=m) l).eq x y,bs.eq]
  have cl : C.SeparatingLeft := by
    intro x hx
    have hl (j : ℕ) (hj : j ≤ m) : l ((T ^ j) x) = 0 := by
      have e := hx ((T^j) v)
      rw [hc, qv, map_zero, add_zero, hankelRead hv x j hj] at e
      exact e
    have eq : q x = 0 := by
      apply bn.1
      intro y
      have hy : y.val ∈ LinearMap.range Q := by rw [← hU]; exact y.property
      obtain ⟨z,hz⟩ := hy
      have ey : q z = y := Subtype.ext hz
      have e := hx z
      have h1 : hankel T m l x z = 0 := by
        rw [hankelApp]
        exact sum_eq_zero fun i hi => by rw [hl i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul]
      rwa [hc,ey,h1,zero_add] at e
    have hP : proj T m l v x = 0 := by
      rw [projApp]
      exact sum_eq_zero fun i hi => by rw [hl i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_smul]
    have e : Q x = 0 := congrArg Subtype.val eq
    simpa [hQ,hP] using e
  refine ⟨C,cs,⟨cl,fun x hx => cl x fun y => (cs.eq x y).trans (hx y)⟩,fun x y => ?_⟩
  rw [hc,hc,hankelT h0,hq,hq,bt]

private theorem existence (k : Type) [Field k] (d : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    Module.finrank k V = d → ∀ T : Module.End k V, IsNilpotent T →
    ∃ B : LinearMap.BilinForm k V, B.IsSymm ∧ B.Nondegenerate ∧
      ∀ x y, B (T x) y = B x (T y) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd T ht
    cases subsingleton_or_nontrivial V with
    | inl h =>
      exact ⟨0, ⟨fun _ _ => rfl⟩, ⟨fun _ _ => h.elim ..,fun _ _ => h.elim ..⟩,fun _ _ => rfl⟩
    | inr h =>
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (pos_nilpotencyClass_iff.mpr ht).ne'
      obtain ⟨h0,hn⟩ := nilpotencyClass_eq_succ_iff.mp hm
      obtain ⟨v,hv⟩ : ∃ v, (T ^ m) v ≠ 0 := by
        by_contra! hc
        exact hn (LinearMap.ext hc)
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hv
      obtain ⟨w,hw⟩ := normChain h0 l v hl
      let Q : Module.End k V := 1 - proj T m l w
      let U := LinearMap.range Q
      have hU : ∀ x ∈ U, T x ∈ U := by
        rintro _ ⟨x,rfl⟩
        exact ⟨T x,by simp [Q,projT h0]⟩
      have hlt : U < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro e
        have inject : Function.Injective Q :=
          LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp e)
        have ew : w = 0 := inject (by simp [Q,projFix hw])
        simpa [ew] using hw m
      have hdim : Module.finrank k U < d := by
        simpa [hd] using Submodule.finrank_lt_finrank_of_lt hlt
      have hu : IsNilpotent (T.restrict (p := U) (q := U) hU) :=
        Module.End.isNilpotent.restrict (p := U) (fun _ hx => hU _ hx) ht
      obtain ⟨B,bs,bn,bt⟩ := ih _ hdim U rfl _ hu
      exact assemble h0 hw Q rfl U rfl hU B bs bn bt
end HallNil

theorem nilForm {k V : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : Module.End k V) (hT : IsNilpotent T) :
    ∃ B : LinearMap.BilinForm k V, B.IsSymm ∧ B.Nondegenerate ∧
      ∀ x y, B (T x) y = B x (T y) :=
  HallNil.existence k _ V rfl T hT


theorem nilDim {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : LinearMap.BilinForm k V) (sym : B.IsSymm) (nd : B.Nondegenerate)
    (T : Module.End k V) (sa : ∀ x y, B (T x) y = B x (T y)) (L : Submodule k V) (j : ℕ) :
    Module.finrank k (B.orthogonal L ⊓ LinearMap.ker (T^j) : Submodule k V) =
      Module.finrank k (L.comap (T^j)) - Module.finrank k L := by
  have hpow (a : ℕ) (x y : V) : B ((T^a) x) y = B x ((T^a) y) := by
    induction a generalizing x y with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp,sa,ih]
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ']
  let f : Module.End k V := T^j
  have hperp : B.orthogonal (LinearMap.range f ⊔ L) =
      (B.orthogonal L ⊓ LinearMap.ker f : Submodule k V) := by
    ext y
    rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf,
      LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
    constructor
    · intro h
      refine ⟨fun x hx => h x (Submodule.mem_sup_right hx),nd.1 _ ?_⟩
      intro x
      rw [sym.eq, ← hpow j]
      exact h _ (Submodule.mem_sup_left (LinearMap.mem_range_self f x))
    · rintro ⟨h,hf⟩ z hz
      obtain ⟨x,⟨u,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add,LinearMap.add_apply,h w hw,add_zero]
      exact (hpow j u y).trans (by change B u (f y) = 0;rw [hf,map_zero])
  change Module.finrank k (B.orthogonal L ⊓ LinearMap.ker f : Submodule k V) =
      Module.finrank k (L.comap f) - Module.finrank k L
  rw [← hperp,LinearMap.BilinForm.finrank_orthogonal nd]
  have hf := LinearMap.rank_comap f L
  rw [← Module.finrank_eq_rank,← Module.finrank_eq_rank,← Module.finrank_eq_rank,
    ← Nat.cast_add,Nat.cast_inj] at hf
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) L
  omega


theorem Conjectures.Liuxiv.V1NilpotentHallInvolution : (∀ (k V : Type) [Field k] [Finite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : Module.End k V), IsNilpotent T →
  let S := {L : Submodule k V // ∀ x ∈ L, T x ∈ L}
  let a := fun (L : S) (j : ℕ) =>
    Module.finrank k (L.val ⊓ LinearMap.ker (T ^ j) : Submodule k V)
  let b := fun (L : S) (j : ℕ) =>
    Module.finrank k (L.val.comap (T ^ j)) - Module.finrank k L.val
  (∃ D : Equiv.Perm S, Function.Involutive D ∧
    (∀ L M, (D L).val ≤ (D M).val ↔ M.val ≤ L.val) ∧
    ∀ L, a (D L) = b L ∧ b (D L) = a L) ∧
  ∀ α β : ℕ → ℕ,
    Nat.card {L : S // a L = α ∧ b L = β} =
    Nat.card {L : S // a L = β ∧ b L = α}) := by
  classical
  intro k V _ _ _ _ _ T hT S a b
  obtain ⟨B,sym,nd,sa⟩ := nilForm T hT
  let D (L : S) : S := ⟨B.orthogonal L.val, by
    intro x hx y hy
    rw [← sa]
    exact hx _ (L.property y hy)⟩
  have inv : Function.Involutive D := by
    intro L
    exact Subtype.ext (LinearMap.BilinForm.orthogonal_orthogonal nd sym.isRefl L.val)
  have anti (L M : S) (h : M.val ≤ L.val) : (D L).val ≤ (D M).val :=
    fun x hx y hy => hx _ (h hy)
  have ab (L : S) : a (D L) = b L := funext (nilDim B sym nd T sa L.val)
  have ba (L : S) : b (D L) = a L := (ab (D L)).symm.trans (congrArg a (inv L))
  constructor
  · refine ⟨⟨D,D,inv,inv⟩,inv,?_,fun L => ⟨ab L,ba L⟩⟩
    intro L M
    exact ⟨fun h => by simpa only [inv M,inv L] using anti (D M) (D L) h, anti L M⟩
  · intro α β
    apply Nat.card_congr
    exact {
      toFun := fun L => ⟨D L.1,(ab _).trans L.2.2,(ba _).trans L.2.1⟩
      invFun := fun L => ⟨D L.1,(ab _).trans L.2.2,(ba _).trans L.2.1⟩
      left_inv := fun L => Subtype.ext (inv L.1)
      right_inv := fun L => Subtype.ext (inv L.1) }
