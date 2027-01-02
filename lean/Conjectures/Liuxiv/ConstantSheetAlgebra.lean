import Conjectures.Liuxiv.HenselEtaleInertia

noncomputable section
namespace Liuxiv.ConstantSheetAlgebra
open scoped TensorProduct

variable (k l S : Type) [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]
    [CommRing S] [Algebra k S] [Algebra l S] [IsScalarTower k l S]

def Coordinates (e : (S ⊗[k] l) ≃ₐ[S] (Fin (Module.finrank k l) → S)) : Prop :=
  ∀ s : S, ∀ b : l, ∀ i, e (s ⊗ₜ[k] b) i =
    s * algebraMap l S (b ^ (Fintype.card k ^ i.val))

private lemma pow_card_k_ringHom (k S : Type) [Field k] [Fintype k]
    [CommRing S] [Algebra k S] :
    ∃ φ : S →ₐ[k] S, ∀ s : S, φ s = s ^ Fintype.card k := by
  by_cases hsub : Subsingleton S
  · refine ⟨AlgHom.id k S, fun s => Subsingleton.elim _ _⟩
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨p, hchar_k⟩ := CharP.exists k
    have : CharP k p := hchar_k
    have hp : p.Prime :=
      (CharP.char_is_prime_or_zero k p).resolve_right (CharP.char_ne_zero_of_finite k p)
    have : Fact p.Prime := ⟨hp⟩
    have : CharP S p := (RingHom.charP_iff_charP (algebraMap k S) p).mp hchar_k
    obtain ⟨n, _, hcard⟩ := FiniteField.card k p
    have hpow : ∀ s : S, iterateFrobenius S p n s = s ^ Fintype.card k := by
      intro s
      rw [iterateFrobenius_def, hcard]
    refine ⟨{
      toRingHom := iterateFrobenius S p n
      commutes' := fun a => by
        change iterateFrobenius S p n (algebraMap k S a) = algebraMap k S a
        rw [hpow, ← map_pow, FiniteField.pow_card]
    }, hpow⟩

private lemma pow_card_k_iter_algHom (k l : Type) [Field k] [Field l] [Fintype k] [Fintype l]
    [Algebra k l] (m : ℕ) :
    ∃ σ : l →ₐ[k] l, ∀ b : l, σ b = b ^ (Fintype.card k ^ m) := by
  obtain ⟨φ, hφ⟩ := pow_card_k_ringHom k l
  induction m with
  | zero =>
    refine ⟨AlgHom.id k l, fun b => by simp⟩
  | succ m ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨φ.comp σ, fun b => by
      simp only [AlgHom.coe_comp, Function.comp_apply, hφ, hσ, ← pow_mul, pow_succ]⟩

private lemma card_l_eq_pow_finrank (k l : Type) [Field k] [Field l] [Fintype k] [Fintype l]
    [Algebra k l] :
    Fintype.card l = Fintype.card k ^ Module.finrank k l := by
  have : Module.Finite k l := Module.Finite.of_finite
  simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := k) (V := l)

private lemma coordMap_exists (k l A : Type) [Field k] [Field l] [Fintype k] [Fintype l]
    [Algebra k l] [CommRing A] [Algebra k A] [Algebra l A] [IsScalarTower k l A] :
    ∃ φ : (A ⊗[k] l) →ₐ[A] (Fin (Module.finrank k l) → A),
      ∀ a : A, ∀ b : l, ∀ i, φ (a ⊗ₜ[k] b) i =
        a * algebraMap l A (b ^ (Fintype.card k ^ i.val)) := by
  let d := Module.finrank k l
  have hσ : ∀ i : Fin d, ∃ σ : l →ₐ[k] l, ∀ b : l, σ b = b ^ (Fintype.card k ^ i.val) :=
    fun i => pow_card_k_iter_algHom k l i.val
  choose σ hσ using hσ
  let comp : ∀ i : Fin d, (A ⊗[k] l) →ₐ[A] A := fun i =>
    Algebra.TensorProduct.lift (AlgHom.id A A)
      ((IsScalarTower.toAlgHom k l A).comp (σ i))
      (fun _ _ => mul_comm _ _)
  let φ : (A ⊗[k] l) →ₐ[A] (Fin d → A) := AlgHom.pi comp
  refine ⟨φ, fun a b i => ?_⟩
  exact (Algebra.TensorProduct.lift_tmul (AlgHom.id A A)
    ((IsScalarTower.toAlgHom k l A).comp (σ i)) (fun _ _ => mul_comm _ _) a b).trans
    (by simp [hσ i])

private lemma sheets_base (k l : Type) [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l] :
    ∃ e : (l ⊗[k] l) ≃ₐ[l] (Fin (Module.finrank k l) → l), Coordinates k l l e := by
  classical
  let d := Module.finrank k l
  obtain ⟨φ, hφ⟩ := coordMap_exists k l l
  have hsurj : Function.Surjective φ := by
    have hsep : ∀ i j : Fin d, i ≠ j → ∃ z : l ⊗[k] l, φ z i ≠ φ z j := by
      intro i j hij
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := lˣ)
      refine ⟨(1 : l) ⊗ₜ[k] (ζ : l), ?_⟩
      rw [hφ, hφ, one_mul, one_mul, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      intro heq
      have hcard_l : Fintype.card l = Fintype.card k ^ d := card_l_eq_pow_finrank k l
      have hord : orderOf ζ = Fintype.card k ^ d - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard_l]
      have hq : 1 < Fintype.card k := Fintype.one_lt_card
      have hlt_ord : ∀ a b : Fin d, a.val < b.val →
          ((ζ : l) ^ (Fintype.card k ^ a.val)) ≠ ((ζ : l) ^ (Fintype.card k ^ b.val)) := by
        intro a b hab hEq
        have hunit : ζ ^ (Fintype.card k ^ a.val) = ζ ^ (Fintype.card k ^ b.val) := by
          apply Units.ext
          simpa using hEq
        have hpow_lt : Fintype.card k ^ a.val < Fintype.card k ^ b.val :=
          Nat.pow_lt_pow_right hq hab
        have hdiff_pos : 0 < Fintype.card k ^ b.val - Fintype.card k ^ a.val :=
          Nat.sub_pos_of_lt hpow_lt
        have hpow_one : ζ ^ (Fintype.card k ^ b.val - Fintype.card k ^ a.val) = 1 := by
          apply mul_right_cancel (b := ζ ^ (Fintype.card k ^ a.val))
          rw [← pow_add, Nat.sub_add_cancel hpow_lt.le, one_mul, hunit]
        have hdvd : orderOf ζ ∣ Fintype.card k ^ b.val - Fintype.card k ^ a.val :=
          orderOf_dvd_of_pow_eq_one hpow_one
        have hle : orderOf ζ ≤ Fintype.card k ^ b.val - Fintype.card k ^ a.val :=
          Nat.le_of_dvd hdiff_pos hdvd
        have hbd : Fintype.card k ^ b.val ≤ Fintype.card k ^ (d - 1) :=
          Nat.pow_le_pow_right hq.le (Nat.le_sub_one_of_lt b.isLt)
        have hqa_pos : 1 ≤ Fintype.card k ^ a.val := Nat.one_le_pow _ _ (by omega)
        have hd_pos : 1 ≤ d := by omega
        have hstrict : Fintype.card k ^ (d - 1) < Fintype.card k ^ d :=
          Nat.pow_lt_pow_right hq (by omega)
        rw [hord] at hle
        omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hlt_ord i j hlt heq
      · exact hlt_ord j i hgt heq.symm
    have hbasis : ∀ i : Fin d, ∃ u : l ⊗[k] l, φ u = Pi.single i 1 := by
      intro i
      have hpair : ∀ j : Fin d, j ≠ i → ∃ w : l ⊗[k] l, φ w i = 1 ∧ φ w j = 0 := by
        intro j hji
        obtain ⟨z, hz⟩ := hsep i j hji.symm
        have hne : φ z i - φ z j ≠ 0 := sub_ne_zero.mpr hz
        refine ⟨(φ z i - φ z j)⁻¹ • (z - algebraMap l (l ⊗[k] l) (φ z j)), ?_, ?_⟩
        · simp [map_smul, map_sub, hφ, inv_mul_cancel₀ hne]
        · simp [map_smul, map_sub, hφ]
      choose w hw using fun j : {j : Fin d // j ≠ i} => hpair j.1 j.2
      let u : l ⊗[k] l := ∏ j : {j : Fin d // j ≠ i}, w j
      refine ⟨u, ?_⟩
      ext r
      by_cases hri : r = i
      · subst hri
        simp only [u, map_prod, Finset.prod_apply, Pi.single_eq_same]
        exact Finset.prod_eq_one fun j _ => (hw j).1
      · simp only [u, map_prod, Finset.prod_apply, Pi.single_eq_of_ne hri]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨r, hri⟩) (hw ⟨r, hri⟩).2
    choose u hu using hbasis
    intro f
    refine ⟨∑ i : Fin d, f i • u i, ?_⟩
    ext r
    simp [map_sum, map_smul, hu, Pi.single_apply]
  have : Module.Finite k l := Module.Finite.of_finite
  let bk : Module.Basis (Fin d) k l := Module.finBasis k l
  let bl : Module.Basis (Fin d) l (l ⊗[k] l) := bk.baseChange l
  have : Module.Finite l (l ⊗[k] l) := Module.Finite.of_basis bl
  have hfinrank : Module.finrank l (l ⊗[k] l) = Module.finrank l (Fin d → l) := by
    rw [Module.finrank_eq_card_basis bl, Module.finrank_fin_fun, Fintype.card_fin]
  have hbij : Function.Bijective φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hfinrank).mpr
      hsurj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective φ hbij, fun s b i => hφ s b i⟩

theorem sheets (A : Type) [CommRing A] [Algebra k A] [Algebra l A] [IsScalarTower k l A] :
    ∃! e, Coordinates k l A e := by
  classical
  let d := Module.finrank k l
  obtain ⟨el, hel⟩ := sheets_base k l
  obtain ⟨φ, hφ⟩ := coordMap_exists k l A
  let incl : (l ⊗[k] l) →ₐ[k] (A ⊗[k] l) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k l A) (AlgHom.id k l)
  let v : Fin d → A ⊗[k] l := fun i => incl (el.symm (Pi.single i 1))
  let ψ : (Fin d → A) → A ⊗[k] l := fun f => ∑ i : Fin d, f i • v i
  have hφ_incl : ∀ w : l ⊗[k] l, ∀ i : Fin d, φ (incl w) i = algebraMap l A (el w i) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      intro i
      rw [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply, hφ, hel,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul]
    | add x y hx hy =>
      intro i
      simp only [map_add, Pi.add_apply, hx i, hy i]
  have hφ_v : ∀ i : Fin d, φ (v i) = Pi.single i 1 := by
    intro i
    ext j
    rw [hφ_incl, AlgEquiv.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hright : Function.RightInverse ψ φ := by
    intro f
    ext j
    simp [ψ, map_sum, map_smul, hφ_v, Pi.single_apply]
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [ψ, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
    | tmul a b =>
      have hbase : (1 : l) ⊗ₜ[k] b =
          ∑ i : Fin d, (el ((1 : l) ⊗ₜ[k] b) i) • el.symm (Pi.single i 1) := by
        apply el.injective
        ext j
        simp [map_sum, map_smul, Pi.single_apply]
      have hincl_smul : ∀ (c : l) (w : l ⊗[k] l),
          incl (c • w) = algebraMap l A c • incl w := by
        intro c w
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => simp [smul_add, map_add, hx, hy]
        | tmul x y =>
          change incl ((c * x) ⊗ₜ[k] y) = algebraMap l A c • incl (x ⊗ₜ[k] y)
          simp only [incl, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
            AlgHom.id_apply, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
      have h1 : (1 : A) ⊗ₜ[k] b =
          ∑ i : Fin d, algebraMap l A (b ^ (Fintype.card k ^ i.val)) • v i := by
        have hstep := congrArg incl hbase
        simp only [incl, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          map_sum] at hstep
        rw [hstep]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hincl_smul, hel, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
      have h2 : a ⊗ₜ[k] b = a • ((1 : A) ⊗ₜ[k] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_rhs => rw [h2, h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hφ, smul_smul]
  let e : (A ⊗[k] l) ≃ₐ[A] (Fin d → A) := AlgEquiv.ofBijective φ ⟨hleft.injective, hright.surjective⟩
  refine ⟨e, fun a b i => hφ a b i, ?_⟩
  intro e' he'
  apply AlgEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    ext i
    rw [he' a b i]
    exact (hφ a b i).symm

theorem levels (e : (S ⊗[k] l) ≃ₐ[S] (Fin (Module.finrank k l) → S))
    (he : Coordinates k l S e) (I : Ideal S) (z : S ⊗[k] l) :
    z ∈ I.map (algebraMap S (S ⊗[k] l)) ↔ ∀ i, e z i ∈ I := by
  classical
  have _ := he
  have _ := Fintype.card l
  have _ := IsScalarTower.algebraMap_eq k l S
  let d := Module.finrank k l
  constructor
  · intro hz i
    let ev : (S ⊗[k] l) →ₐ[S] S := (Pi.evalAlgHom S (fun _ : Fin d => S) i).comp e.toAlgHom
    have hev : ∀ s : S, ev (algebraMap S (S ⊗[k] l) s) = s := fun s => by
      change e (algebraMap S (S ⊗[k] l) s) i = s
      rw [AlgEquiv.commutes]
      rfl
    have hmap : Ideal.map ev.toRingHom (I.map (algebraMap S (S ⊗[k] l))) ≤ I := by
      rw [Ideal.map_map]
      have hcomp : ev.toRingHom.comp (algebraMap S (S ⊗[k] l)) = RingHom.id S := by
        ext s; exact hev s
      rw [hcomp, Ideal.map_id]
    exact hmap (Ideal.mem_map_of_mem ev.toRingHom hz)
  · intro hz
    have hdecomp : z = ∑ i : Fin d, (e z i) • e.symm (Pi.single i 1) := by
      apply e.injective
      ext j
      simp [map_sum, map_smul, Pi.single_apply]
    rw [hdecomp]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap S (S ⊗[k] l)) (hz i))

private lemma finRotate_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    finRotate n i = i + 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero => exact Fin.ext (by omega)
    | succ m' => simp

private lemma finRotate_symm_eq_sub_one {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n).symm i = i - 1 := by
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, finRotate_eq_add_one, sub_add_cancel]

private lemma fin_ofNat_succ {n : ℕ} [NeZero n] (m : ℕ) :
    Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    cases k with
    | zero => exact Fin.ext (by omega)
    | succ k' =>
      apply Fin.ext
      simp [Fin.val_add, Nat.add_mod]

private lemma finRotate_iter_eq {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    (finRotate n)^[m] i = i + Fin.ofNat n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', finRotate_eq_add_one, ih, fin_ofNat_succ, add_assoc]

private lemma finRotate_symm_iter_eq {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    (finRotate n).symm^[m] i = i - Fin.ofNat n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', finRotate_symm_eq_sub_one, ih, fin_ofNat_succ, sub_sub]

private lemma fin_val_add_one_eq {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : (1 : Fin (m' + 2)).val = 1 := by simp
      rw [Fin.val_add, h1]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)

theorem rotation (e : (S ⊗[k] l) ≃ₐ[S] (Fin (Module.finrank k l) → S))
    (he : Coordinates k l S e) :
    ∃ (F : (S ⊗[k] l) →ₐ[k] (S ⊗[k] l)) (D : (S ⊗[k] l) ≃ₐ[S] (S ⊗[k] l)),
      (∀ s : S, ∀ b : l, F (s ⊗ₜ[k] b) = (s ^ Fintype.card k) ⊗ₜ[k] b ∧
        D (s ⊗ₜ[k] b) = s ⊗ₜ[k] (b ^ Fintype.card k)) ∧
      (∀ z i, e (F z) (finRotate (Module.finrank k l) i) = (e z i) ^ Fintype.card k ∧
        e (D z) i = e z (finRotate (Module.finrank k l) i) ∧
        e (F^[Module.finrank k l] z) i = (e z i) ^ Fintype.card l) ∧
      (∀ z, D z = z ↔ ∃! s : S, z = s ⊗ₜ[k] (1 : l)) ∧
      (∀ J : Ideal (S ⊗[k] l), J.map D.toRingEquiv.toRingHom = J ↔
        ∃! I : Ideal S, J = I.map (algebraMap S (S ⊗[k] l))) := by
  classical
  dsimp only [Coordinates] at he
  let d := Module.finrank k l
  have hd_pos : 0 < d := Module.finrank_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hcard_l : Fintype.card l = Fintype.card k ^ d := card_l_eq_pow_finrank k l
  obtain ⟨φS, hφS⟩ := pow_card_k_ringHom k S
  let F : (S ⊗[k] l) →ₐ[k] (S ⊗[k] l) := Algebra.TensorProduct.map φS (AlgHom.id k l)
  let rotEquiv : (Fin d → S) ≃ₐ[S] (Fin d → S) := {
    toFun := fun f i => f (finRotate d i)
    invFun := fun f i => f ((finRotate d).symm i)
    left_inv := fun f => by ext i; simp [sub_add_cancel]
    right_inv := fun f => by ext i; simp [add_sub_cancel_right]
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
  }
  let D : (S ⊗[k] l) ≃ₐ[S] (S ⊗[k] l) := (e.trans rotEquiv).trans e.symm
  have hD_coord : ∀ z i, e (D z) i = e z (finRotate d i) := by
    intro z i
    simp [D, rotEquiv]
  have hrot_iter : ∀ (n : ℕ) (i : Fin d), (finRotate d)^[n] i = i + Fin.ofNat d n :=
    finRotate_iter_eq
  have hrot_symm_iter : ∀ (n : ℕ) (i : Fin d), (finRotate d).symm^[n] i = i - Fin.ofNat d n :=
    finRotate_symm_iter_eq
  have hpow_rot : ∀ (b : l) (i : Fin d),
      b ^ (Fintype.card k ^ (finRotate d i).val) = (b ^ (Fintype.card k ^ i.val)) ^ Fintype.card k := by
    intro b i
    rw [← pow_mul, ← pow_succ, finRotate_eq_add_one, fin_val_add_one_eq]
    split_ifs with hlast
    · rw [pow_zero, pow_one, hlast, ← hcard_l, FiniteField.pow_card]
    · rfl
  have hF_tmul : ∀ s : S, ∀ b : l, F (s ⊗ₜ[k] b) = (s ^ Fintype.card k) ⊗ₜ[k] b := by
    intro s b
    simp [F, Algebra.TensorProduct.map_tmul, hφS]
  have hD_tmul : ∀ s : S, ∀ b : l, D (s ⊗ₜ[k] b) = s ⊗ₜ[k] (b ^ Fintype.card k) := by
    intro s b
    apply e.injective
    ext i
    rw [hD_coord, he, he, hpow_rot]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
  have hF_coord : ∀ z i, e (F z) (finRotate d i) = (e z i) ^ Fintype.card k := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      intro i
      rw [map_add, map_add, Pi.add_apply, hx i, hy i, ← hφS, ← hφS, ← map_add, hφS,
        map_add, Pi.add_apply]
    | tmul s b =>
      intro i
      rw [hF_tmul, he, he, hpow_rot, map_pow, mul_pow]
  have hF_iter : ∀ n z i,
      e (F^[n] z) ((finRotate d)^[n] i) = (e z i) ^ (Fintype.card k ^ n) := by
    intro n
    induction n with
    | zero => intro z i; simp
    | succ n ih =>
      intro z i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hF_coord, ih, ← pow_mul, pow_succ]
  have hrot_pow_d : ∀ i : Fin d, (finRotate d)^[d] i = i := by
    intro i
    rw [hrot_iter, Fin.ofNat_self, add_zero]
  have hF_d : ∀ z i, e (F^[d] z) i = (e z i) ^ Fintype.card l := by
    intro z i
    have h := hF_iter d z i
    rw [hrot_pow_d i, ← hcard_l] at h
    exact h
  have hrot_trans : ∀ (f : Fin d → S), (∀ i, f (finRotate d i) = f i) →
      ∀ i, f i = f 0 := by
    intro f hf i
    have hiter : ∀ n : ℕ, f ((finRotate d)^[n] 0) = f 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hf, ih]
    have hi : (finRotate d)^[i.val] 0 = i := by
      rw [hrot_iter, zero_add, Fin.ofNat_val_eq_self]
    rw [← hi, hiter i.val]
  refine ⟨F, D, fun s b => ⟨hF_tmul s b, hD_tmul s b⟩,
    fun z i => ⟨hF_coord z i, hD_coord z i, hF_d z i⟩, ?_, ?_⟩
  · intro z
    constructor
    · intro hDz
      have hconst : ∀ i, e z i = e z 0 :=
        hrot_trans (e z) (fun i => by rw [← hD_coord, hDz])
      refine ⟨e z 0, ?_, ?_⟩
      · apply e.injective
        ext i
        rw [hconst i, he, one_pow, map_one, mul_one]
      · intro s hs
        have h0 := congrFun (congrArg e hs) 0
        rw [he, one_pow, map_one, mul_one] at h0
        exact h0.symm
    · rintro ⟨s, rfl, _⟩
      rw [hD_tmul, one_pow]
  · intro J
    constructor
    · intro hJD
      let I : Ideal S := J.comap (algebraMap S (S ⊗[k] l))
      have hJ_mem_coord : ∀ z ∈ J, ∀ i, e z i ∈ I := by
        intro z hz i
        have hD_pow : ∀ n : ℕ, (D^[n] z) ∈ J := by
          intro n
          induction n with
          | zero => exact hz
          | succ n ih =>
            rw [Function.iterate_succ_apply', ← hJD]
            exact Ideal.mem_map_of_mem D.toRingEquiv.toRingHom ih
        have hall_rot : ∀ n : ℕ, (e z i) • e.symm (Pi.single ((finRotate d).symm^[n] i) 1) ∈ J := by
          intro n
          have hDn : e (D^[n] z) ((finRotate d).symm^[n] i) = e z i := by
            have hstep : ∀ m w r, e (D^[m] w) r = e w ((finRotate d)^[m] r) := by
              intro m
              induction m with
              | zero => intro w r; rfl
              | succ m ih =>
                intro w r
                rw [Function.iterate_succ_apply', hD_coord, ih, ← Function.iterate_succ_apply]
            rw [hstep, hrot_iter, hrot_symm_iter, sub_add_cancel]
          have hmul : (e z i) • e.symm (Pi.single ((finRotate d).symm^[n] i) 1) =
              e.symm (Pi.single ((finRotate d).symm^[n] i) 1) * D^[n] z := by
            apply e.injective
            ext r
            by_cases hr : r = (finRotate d).symm^[n] i
            · subst hr; simp [hDn]
            · simp [Pi.single_eq_of_ne hr]
          rw [hmul]
          exact J.mul_mem_left _ (hD_pow n)
        have hsurj_rot : ∀ j : Fin d, ∃ n : ℕ, (finRotate d).symm^[n] i = j := by
          intro j
          refine ⟨(i - j).val, ?_⟩
          rw [hrot_symm_iter, Fin.ofNat_val_eq_self, sub_sub_cancel]
        have heach : ∀ j : Fin d, (e z i) • e.symm (Pi.single j 1) ∈ J := by
          intro j
          obtain ⟨n, hn⟩ := hsurj_rot j
          rw [← hn]
          exact hall_rot n
        have hsum : (e z i) ⊗ₜ[k] (1 : l) = ∑ j : Fin d, (e z i) • e.symm (Pi.single j 1) := by
          apply e.injective
          ext r
          rw [he, one_pow, map_one, mul_one]
          simp [map_sum, map_smul, Pi.single_apply]
        change algebraMap S (S ⊗[k] l) (e z i) ∈ J
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hsum]
        exact Ideal.sum_mem _ fun j _ => heach j
      refine ⟨I, ?_, ?_⟩
      · ext z
        rw [levels k l S e he I z]
        constructor
        · exact hJ_mem_coord z
        · intro hz
          have hdecomp : z = ∑ i : Fin d, e.symm (Pi.single i 1) * ((e z i) ⊗ₜ[k] (1 : l)) := by
            apply e.injective
            ext r
            simp only [map_sum, map_mul, AlgEquiv.apply_symm_apply, Finset.sum_apply,
              Pi.mul_apply, he, one_pow, map_one, mul_one, Pi.single_apply, ite_mul, one_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hdecomp]
          exact Ideal.sum_mem _ fun i _ => J.mul_mem_left _ (hz i)
      · intro I' hI'
        ext s
        have hmem : s ⊗ₜ[k] (1 : l) ∈ I'.map (algebraMap S (S ⊗[k] l)) ↔ s ∈ I' := by
          rw [levels k l S e he I']
          constructor
          · intro h
            have h0 := h 0
            rw [he, one_pow, map_one, mul_one] at h0
            exact h0
          · intro hs i
            rw [he, one_pow, map_one, mul_one]
            exact hs
        change s ∈ I' ↔ algebraMap S (S ⊗[k] l) s ∈ J
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          hI', hmem]
    · rintro ⟨I, rfl, _⟩
      ext z
      constructor
      · intro hz
        rw [levels k l S e he I]
        have hle : Ideal.map D.toRingEquiv.toRingHom (I.map (algebraMap S (S ⊗[k] l))) ≤
            I.map (algebraMap S (S ⊗[k] l)) := by
          rw [Ideal.map_map]
          have hcomp : D.toRingEquiv.toRingHom.comp (algebraMap S (S ⊗[k] l)) =
              algebraMap S (S ⊗[k] l) := by
            ext s
            exact D.commutes s
          rw [hcomp]
        exact (levels k l S e he I z).mp (hle hz)
      · intro hz
        have hinv : D.symm z ∈ I.map (algebraMap S (S ⊗[k] l)) := by
          rw [levels k l S e he I] at hz ⊢
          intro i
          have h1 : e (D (D.symm z)) i = e (D.symm z) (finRotate d i) := hD_coord (D.symm z) i
          have h2 : e z ((finRotate d).symm i) ∈ I := hz ((finRotate d).symm i)
          have h3 : e (D.symm z) i = e z ((finRotate d).symm i) := by
            have := hD_coord (D.symm z) ((finRotate d).symm i)
            rw [AlgEquiv.apply_symm_apply, Equiv.apply_symm_apply] at this
            exact this.symm
          rw [h3]
          exact h2
        have hmem := Ideal.mem_map_of_mem D.toRingEquiv.toRingHom hinv
        simpa using hmem

theorem baseChange (T : Type) [CommRing T] [Algebra k T] [Algebra l T] [IsScalarTower k l T]
    (f : S →ₐ[l] T)
    (e : (S ⊗[k] l) ≃ₐ[S] (Fin (Module.finrank k l) → S))
    (d : (T ⊗[k] l) ≃ₐ[T] (Fin (Module.finrank k l) → T))
    (he : Coordinates k l S e) (hd : Coordinates k l T d) (z : S ⊗[k] l) :
    ∀ i, d (Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k l) z) i = f (e z i) := by
  have _ := Fintype.card l
  dsimp only [Coordinates] at he hd
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    intro i
    simp [map_add, hx i, hy i]
  | tmul s b =>
    intro i
    rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars', AlgHom.id_apply,
      hd, he, map_mul, AlgHom.commutes]

end Liuxiv.ConstantSheetAlgebra
