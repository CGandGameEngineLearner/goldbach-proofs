import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Supertrace of a permutation of graded tensor factors

Jihao Liu, *Global Langlands functoriality over function fields*, `liuxiv:2612.0205v1`, p. 414
(proof of Theorem 12.9), with the same computation on pp. 444 and 1301. In version 2 this is
Proposition 24.3(3), p. 373.

Let `V` have a finite basis `κ` of homogeneous vectors of degrees `d`, and let `φ` act on the basis
vector `a` by `lam a`. On the tensor power of `V` indexed by a finite set `O`, compose `φ` on every
factor with the permutation `σ` of the factors, with Koszul signs. The supertrace is the product
over the orbits `c` of `σ` of the supertraces of `φ ^ |c|`.

For the compactly supported cohomology of `𝔾ₘ`, with Frobenius `1` in degree one and `q` in degree
two, this is `∏ (q ^ |c| - 1)`. The identification of the geometric Frobenius on the cohomology of
the torus with this operator is not part of this file.
-/

namespace Liuxiv.KoszulPermutationSupertrace

open Equiv.Perm

universe u v w

section Sign

variable {O : Type u} [LinearOrder O] [Fintype O]

/-- The Koszul sign of `σ` on factors whose parity is recorded by `odd`: one factor `-1` for every
pair of odd factors whose order is reversed. -/
def koszulSign (odd : O → Prop) [DecidablePred odd] (σ : Equiv.Perm O) : ℤˣ :=
  ∏ p : O × O, if p.1 < p.2 ∧ odd p.1 ∧ odd p.2 ∧ σ p.2 < σ p.1 then -1 else 1

private theorem prod_pairs {M : Type*} [CommMonoid M] (H : O × O → M) (hd : ∀ a, H (a, a) = 1) :
    ∏ p, H p = ∏ p : O × O, if p.1 < p.2 then H p * H p.swap else 1 := by
  have h1 : ∀ p : O × O, H p = (if p.1 < p.2 then H p else 1) * (if p.2 < p.1 then H p else 1) := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.not_gt]
    · subst h
      simp [hd]
    · simp [h, h.not_gt]
  have h2 : ∏ p : O × O, (if p.2 < p.1 then H p else 1) =
      ∏ p : O × O, if p.1 < p.2 then H p.swap else 1 :=
    Fintype.prod_equiv (Equiv.prodComm O O) _ _ fun p => by simp
  rw [Finset.prod_congr rfl fun p _ => h1 p, Finset.prod_mul_distrib, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp

private theorem prod_pairs_perm {M : Type*} [CommMonoid M] (g : O → O → M)
    (hg : ∀ a b, g a b = g b a) (σ : Equiv.Perm O) :
    (∏ p : O × O, if p.1 < p.2 then g (σ p.1) (σ p.2) else 1) =
      ∏ p : O × O, if p.1 < p.2 then g p.1 p.2 else 1 := by
  have h1 : (∏ p : O × O, if p.1 < p.2 then g (σ p.1) (σ p.2) else 1) =
      ∏ p : O × O, if σ.symm p.1 < σ.symm p.2 then g p.1 p.2 else 1 :=
    Fintype.prod_equiv (σ.prodCongr σ) _ _ fun p => by simp
  rw [h1, prod_pairs _ fun a => by simp]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 < p.2
  · have hne : σ.symm p.1 ≠ σ.symm p.2 := fun h => hp.ne (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hp, h, h.not_gt]
    · simp [hp, h, h.not_gt, hg p.2 p.1]
  · simp [hp]

/-- The Koszul sign is a cocycle, so the signed permutations compose as they should. -/
theorem koszulSign_mul (odd : O → Prop) [DecidablePred odd] (τ σ : Equiv.Perm O) :
    koszulSign odd (τ * σ) = koszulSign (fun i => odd (σ.symm i)) τ * koszulSign odd σ := by
  let t : Equiv.Perm O → O → O → ℤˣ := fun ρ a b => if (a < b ↔ ρ a < ρ b) then 1 else -1
  have ht : ∀ ρ a b, t ρ a b = t ρ b a := by
    intro ρ a b
    rcases eq_or_ne a b with rfl | hab
    · rfl
    have hρ : ρ a ≠ ρ b := fun h => hab (ρ.injective h)
    simp only [t]
    rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hρ with h' | h' <;>
      simp [h, h', h.not_gt, h'.not_gt]
  have key : ∀ (o : O → Prop) [DecidablePred o] (ρ : Equiv.Perm O), koszulSign o ρ =
      ∏ p : O × O, if p.1 < p.2 then (if o p.1 ∧ o p.2 then t ρ p.1 p.2 else 1) else 1 := by
    intro o _ ρ
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.1 < p.2
    · have hρ : ρ p.1 ≠ ρ p.2 := fun h => hp.ne (ρ.injective h)
      by_cases ho : o p.1 ∧ o p.2
      · rcases lt_or_gt_of_ne hρ with h | h <;> simp [t, hp, ho.1, ho.2, h, h.not_gt]
      · have : ¬(p.1 < p.2 ∧ o p.1 ∧ o p.2 ∧ ρ p.2 < ρ p.1) := fun h => ho ⟨h.2.1, h.2.2.1⟩
        rw [ite_eq_right this, ite_eq_left hp, ite_eq_right ho]
    · simp [hp]
  have hre := prod_pairs_perm (fun a b => if odd (σ.symm a) ∧ odd (σ.symm b) then t τ a b else 1)
    (fun a b => by simp only [ht τ a b, and_comm]) σ
  rw [key, key, key, ← hre, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 < p.2
  · by_cases ho : odd p.1 ∧ odd p.2
    · simp only [hp, ite_true, Equiv.symm_apply_apply, ho, and_self, t, Equiv.Perm.mul_apply]
      by_cases h1 : σ p.1 < σ p.2 <;> by_cases h2 : τ (σ p.1) < τ (σ p.2) <;> simp [h1, h2]
    · simp [hp, ho]
  · simp [hp]

/-- Exchanging two factors `a < b` that are adjacent in the order gives the sign `-1` exactly when
both are odd. -/
theorem koszulSign_swap (odd : O → Prop) [DecidablePred odd] {a b : O} (hab : a ⋖ b) :
    koszulSign odd (Equiv.swap a b) = if odd a ∧ odd b then -1 else 1 := by
  unfold koszulSign
  rw [Finset.prod_eq_single (a, b)]
  · simp [hab.lt]
  · rintro ⟨x, y⟩ _ hne
    rw [ite_eq_right]
    rintro ⟨hxy, -, -, h⟩
    refine hne ?_
    simp only at hxy h
    by_cases hxa : x = a
    · subst hxa
      by_cases hyb : y = b
      · rw [hyb]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.ne' hyb] at h
        exact absurd h (hab.2 hxy)
    · by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hab.lt.trans hxy).ne' hxy.ne'] at h
        exact absurd (hab.lt.trans hxy) h.not_gt
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at h
        by_cases hya : y = a
        · subst hya
          rw [Equiv.swap_apply_left] at h
          exact absurd (hxy.trans hab.lt) h.not_gt
        · by_cases hyb : y = b
          · subst hyb
            rw [Equiv.swap_apply_right] at h
            exact absurd hxy (hab.2 h)
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at h
            exact absurd hxy h.not_gt
  · simp

private theorem sign_eq_prod_pairs {α : Type*} [LinearOrder α] [Fintype α] (σ : Equiv.Perm α) :
    sign σ = ∏ p : α × α, if p.1 < p.2 ∧ σ p.2 < σ p.1 then -1 else 1 := by
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  rw [← sign_permCongr e.toEquiv.symm σ, sign_eq_prod_prod_Iio]
  have h1 : ∀ j : Fin (Fintype.card α), ∀ F : Fin (Fintype.card α) → ℤˣ,
      ∏ i ∈ Finset.Iio j, F i = ∏ i, if i < j then F i else 1 := by
    intro j F
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  simp_rw [h1]
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv ((Equiv.prodComm _ _).trans (e.toEquiv.prodCongr e.toEquiv)) _ _ ?_
  rintro ⟨j, i⟩
  simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_symm, RelIso.coe_fn_toEquiv, e.lt_iff_lt]
  by_cases hij : i < j
  · have hne : σ (e i) ≠ σ (e j) := fun h => hij.ne (e.injective (σ.injective h))
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hij, h, h.not_gt]
    · simp [hij, h, h.not_gt]
  · simp [hij]

/-- If `σ` preserves the set of odd factors, the Koszul sign is the sign of the permutation of the
odd factors. -/
theorem koszulSign_eq_sign (odd : O → Prop) [DecidablePred odd] (σ : Equiv.Perm O)
    (h : ∀ i, odd (σ i) ↔ odd i) : koszulSign odd σ = sign (σ.subtypePerm h) := by
  have hs : sign (σ.subtypePerm h) = ∏ p : {i // odd i} × {i // odd i},
      if p.1 < p.2 ∧ σ.subtypePerm h p.2 < σ.subtypePerm h p.1 then -1 else 1 := by
    convert sign_eq_prod_pairs (σ.subtypePerm h)
  rw [hs]
  refine (Fintype.prod_of_injective
    (fun p : {i // odd i} × {i // odd i} => ((p.1 : O), (p.2 : O))) ?_ _ _ ?_ ?_).symm
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  · rintro ⟨a, b⟩ hp
    rw [ite_eq_right]
    rintro ⟨-, ha, hb, -⟩
    exact hp ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  · rintro ⟨a, b⟩
    simp [a.2, b.2, ← Subtype.coe_lt_coe]

end Sign

section Orbits

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The set of orbits of `σ`. -/
abbrev Orbit {α : Type u} (σ : Equiv.Perm α) : Type u :=
  Quotient (SameCycle.setoid σ)

instance instDecidableEqOrbit (σ : Equiv.Perm α) : DecidableEq (Orbit σ) :=
  @Quotient.decidableEq _ (SameCycle.setoid σ) fun x y => inferInstanceAs (Decidable (SameCycle σ x y))

instance instFintypeOrbit (σ : Equiv.Perm α) : Fintype (Orbit σ) :=
  @Quotient.fintype _ _ (SameCycle.setoid σ) fun x y => inferInstanceAs (Decidable (SameCycle σ x y))

/-- The number of elements of an orbit of `σ`. -/
def orbitLength (σ : Equiv.Perm α) (c : Orbit σ) : ℕ :=
  (Finset.univ.filter fun i => (Quotient.mk (SameCycle.setoid σ) i : Orbit σ) = c).card

omit [Fintype α] [DecidableEq α] in
private theorem mk_eq_iff (σ : Equiv.Perm α) (x y : α) :
    Quotient.mk (SameCycle.setoid σ) x = Quotient.mk (SameCycle.setoid σ) y ↔ SameCycle σ x y :=
  Quotient.eq

theorem orbitLength_pos (σ : Equiv.Perm α) (c : Orbit σ) :
    0 < orbitLength σ c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

private theorem orbitLength_eq_support (σ : Equiv.Perm α) (x : α) (hx : σ x ≠ x) :
    orbitLength σ (Quotient.mk _ x) = (σ.cycleOf x).support.card := by
  unfold orbitLength
  congr 1
  ext y
  rw [Finset.mem_filter, mk_eq_iff, mem_support_cycleOf_iff' hx, sameCycle_comm]
  exact and_iff_right (Finset.mem_univ y)

private theorem orbitLength_eq_one (σ : Equiv.Perm α) (x : α) (hx : σ x = x) :
    orbitLength σ (Quotient.mk _ x) = 1 := by
  unfold orbitLength
  refine Finset.card_eq_one.mpr ⟨x, ?_⟩
  ext y
  rw [Finset.mem_filter, mk_eq_iff, Finset.mem_singleton, sameCycle_comm]
  refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, h ▸ SameCycle.refl σ _⟩⟩
  exact (h.2.eq_of_left hx).symm

/-- The sign of a permutation is the product of `(-1) ^ (|c| + 1)` over its orbits. -/
theorem sign_eq_prod_orbits (σ : Equiv.Perm α) :
    sign σ = ∏ c : Orbit σ, (-1 : ℤˣ) ^ (orbitLength σ c + 1) := by
  rw [sign_of_cycleType', cycleType_def, Multiset.map_map]
  symm
  refine Finset.prod_bij_ne_one
    (fun c _ _ => Quotient.lift (fun x => σ.cycleOf x) (fun _ _ h => SameCycle.cycleOf_eq h) c)
    ?_ ?_ ?_ ?_
  · intro c _ hc
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx : σ x ≠ x := fun h => hc (by rw [orbitLength_eq_one σ x h]; rfl)
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
  · intro c _ hc c' _ hc' h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    have hx : σ x ≠ x := fun h => hc (by rw [orbitLength_eq_one σ x h]; rfl)
    have hy : σ y ≠ y := fun h => hc' (by rw [orbitLength_eq_one σ y h]; rfl)
    have h' : σ.cycleOf x = σ.cycleOf y := h
    have hmem : y ∈ (σ.cycleOf x).support := by
      rw [h', mem_support_cycleOf_iff' hy]
    exact (mk_eq_iff σ x y).mpr ((mem_support_cycleOf_iff' hx).mp hmem)
  · intro g hg _
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hg).1.nonempty_support
    have hgx : g = σ.cycleOf x := cycle_is_cycleOf hx hg
    have hσx : σ x ≠ x := by
      rw [← mem_support]
      exact mem_cycleFactorsFinset_support_le hg hx
    refine ⟨Quotient.mk _ x, Finset.mem_univ _, ?_, hgx.symm⟩
    rw [orbitLength_eq_support σ x hσx, ← hgx, pow_succ]
    simpa using ‹_›
  · intro c _ hc
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx : σ x ≠ x := fun h => hc (by rw [orbitLength_eq_one σ x h]; rfl)
    rw [orbitLength_eq_support σ x hx, pow_succ]
    simp

private theorem sign_subtypePerm_eq_prod (σ : Equiv.Perm α) (P : Orbit σ → Prop)
    [DecidablePred P] (h : ∀ i, P (Quotient.mk _ (σ i)) ↔ P (Quotient.mk _ i)) :
    sign (σ.subtypePerm (p := fun i => P (Quotient.mk _ i)) h) =
      ∏ c, if P c then (-1 : ℤˣ) ^ (orbitLength σ c + 1) else 1 := by
  rw [sign_eq_prod_orbits]
  let τ := σ.subtypePerm (p := fun i => P (Quotient.mk _ i)) h
  let e : Orbit τ → Orbit σ :=
    Quotient.map' (fun x => x.1) fun x y hxy => sameCycle_subtypePerm.mp hxy
  have he : ∀ x, e (Quotient.mk _ x) = Quotient.mk _ x.1 := fun _ => rfl
  have hinj : Function.Injective e := by
    intro c c' hcc
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    rw [he, he, mk_eq_iff] at hcc
    exact (mk_eq_iff τ x y).mpr (sameCycle_subtypePerm.mpr hcc)
  refine Fintype.prod_of_injective e hinj _ _ ?_ ?_
  · intro c hc
    rw [ite_eq_right]
    intro hP
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact hc ⟨Quotient.mk _ ⟨x, hP⟩, rfl⟩
  · intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rw [he, ite_eq_left x.2]
    congr 2
    refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ hab => Subtype.ext hab) ?_
    · intro y hy
      rw [Finset.mem_filter, mk_eq_iff] at hy ⊢
      exact ⟨Finset.mem_univ _, sameCycle_subtypePerm.mp hy.2⟩
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y, by rw [hy']; exact x.2⟩, ?_, rfl⟩
      rw [Finset.mem_filter, mk_eq_iff]
      exact ⟨Finset.mem_univ _, sameCycle_subtypePerm.mpr ((mk_eq_iff σ _ _).mp hy')⟩

end Orbits

section Supertrace

/-- The supertrace of `f` with respect to the parity operator `γ`. -/
noncomputable def superTrace {k : Type u} {M : Type v} [CommRing k] [AddCommGroup M] [Module k M]
    (γ f : Module.End k M) : k :=
  LinearMap.trace k M (γ * f)

/-- Supertraces are multiplicative for tensor products of even operators. -/
theorem superTrace_tensor {k : Type u} {M : Type v} {N : Type w} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k M] [FiniteDimensional k N]
    (γ f : Module.End k M) (γ' f' : Module.End k N) :
    superTrace (TensorProduct.map γ γ') (TensorProduct.map f f') =
      superTrace γ f * superTrace γ' f' := by
  unfold superTrace
  rw [← TensorProduct.map_mul, LinearMap.trace_tensorProduct']

variable {k : Type u} [CommRing k] {κ : Type v} [Fintype κ] [DecidableEq κ]

/-- The operator with eigenvalue `lam a` on the basis vector `a`. -/
def scaleOp (lam : κ → k) : Module.End k (κ → k) :=
  LinearMap.pi fun a => lam a • LinearMap.proj a

omit [Fintype κ] [DecidableEq κ] in
theorem scaleOp_apply (lam : κ → k) (x : κ → k) (a : κ) : scaleOp lam x a = lam a * x a :=
  rfl

/-- The parity operator of the graded space with basis vectors in degrees `d`. -/
def parityOp (d : κ → ℕ) : Module.End k (κ → k) :=
  scaleOp fun a => (-1) ^ d a

theorem superTrace_scaleOp_pow (d : κ → ℕ) (lam : κ → k) (m : ℕ) :
    superTrace (parityOp d) (scaleOp lam ^ m) = ∑ a, (-1) ^ d a * lam a ^ m := by
  have hpow : ∀ (n : ℕ) (x : κ → k) (a : κ), (scaleOp lam ^ n) x a = lam a ^ n * x a := by
    intro n
    induction n with
    | zero => intro x a; simp
    | succ n ih =>
      intro x a
      rw [pow_succ', mul_apply_eq_comp, scaleOp_apply, ih, pow_succ']
      ring
  unfold superTrace
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k κ), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, mul_apply_eq_comp, parityOp,
    scaleOp_apply, hpow, Pi.basisFun_apply, Pi.single_eq_same, mul_one]

variable {O : Type w} [LinearOrder O] [Fintype O]

/-- The basis of the tensor power given by families of basis vectors. -/
noncomputable def tensorBasis (k : Type u) [CommRing k] (κ : Type v) [Fintype κ] [DecidableEq κ]
    (O : Type w) [Fintype O] :
    Module.Basis (O → κ) k (PiTensorProduct k fun _ : O => (κ → k)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun k κ

/-- The permutation `σ` of the tensor factors, with Koszul signs: the factor at `i` moves to
`σ i`. -/
noncomputable def koszulPerm (k : Type u) [CommRing k] {κ : Type v} [Fintype κ] [DecidableEq κ]
    {O : Type w} [LinearOrder O] [Fintype O] (d : κ → ℕ) (σ : Equiv.Perm O) :
    Module.End k (PiTensorProduct k fun _ : O => (κ → k)) :=
  (tensorBasis k κ O).constr k fun q =>
    (((koszulSign (fun i => Odd (d (q i))) σ : ℤˣ) : ℤ) : k) • tensorBasis k κ O (q ∘ σ.symm)

theorem koszulPerm_basis (d : κ → ℕ) (σ : Equiv.Perm O) (q : O → κ) :
    koszulPerm k d σ (tensorBasis k κ O q) =
      (((koszulSign (fun i => Odd (d (q i))) σ : ℤˣ) : ℤ) : k) •
        tensorBasis k κ O (q ∘ σ.symm) :=
  (tensorBasis k κ O).constr_basis k _ q

/-- The signed permutations form an action of the permutation group. -/
theorem koszulPerm_mul (d : κ → ℕ) (τ σ : Equiv.Perm O) :
    koszulPerm k d (τ * σ) = koszulPerm k d τ * koszulPerm k d σ := by
  refine (tensorBasis k κ O).ext fun q => ?_
  rw [mul_apply_eq_comp, koszulPerm_basis, koszulPerm_basis, map_smul, koszulPerm_basis, smul_smul,
    koszulSign_mul]
  push_cast
  rw [mul_comm]
  rfl

omit [LinearOrder O] in
private theorem map_scaleOp_basis (lam : κ → k) (q : O → κ) :
    PiTensorProduct.map (fun _ : O => scaleOp lam) (tensorBasis k κ O q) =
      (∏ i, lam (q i)) • tensorBasis k κ O q := by
  rw [tensorBasis, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  refine Eq.trans (congrArg _ ?_) (MultilinearMap.map_smul_univ (PiTensorProduct.tprod k)
    (fun i => lam (q i)) fun i => Pi.basisFun k κ (q i))
  funext i
  funext a
  rw [scaleOp_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
  rcases eq_or_ne a (q i) with rfl | h
  · rfl
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

omit [Fintype κ] [DecidableEq κ] in
private theorem orbit_weight (d : κ → ℕ) (lam : κ → k) (σ : Equiv.Perm O)
    (f : Orbit σ → κ) :
    (∏ i, (-1 : k) ^ d (f (Quotient.mk _ i))) *
        ((((koszulSign (fun i => Odd (d (f (Quotient.mk _ i)))) σ : ℤˣ) : ℤ) : k) *
          ∏ i, lam (f (Quotient.mk _ i))) =
      ∏ c, (-1) ^ d (f c) * lam (f c) ^ orbitLength σ c := by
  have hfib : ∀ g : Orbit σ → k,
      ∏ i, g (Quotient.mk _ i) = ∏ c, g c ^ orbitLength σ c := by
    intro g
    rw [← Finset.prod_fiberwise Finset.univ (fun i => Quotient.mk (SameCycle.setoid σ) i)]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [orbitLength, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hst : ∀ i, Odd (d (f (Quotient.mk (SameCycle.setoid σ) (σ i)))) ↔
      Odd (d (f (Quotient.mk (SameCycle.setoid σ) i))) := by
    intro i
    rw [(mk_eq_iff σ (σ i) i).mpr (sameCycle_apply_left.mpr (SameCycle.refl σ i))]
  rw [koszulSign_eq_sign _ σ hst, sign_subtypePerm_eq_prod σ (fun c => Odd (d (f c))) hst,
    hfib fun c => (-1) ^ d (f c), hfib fun c => lam (f c)]
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases Nat.even_or_odd (d (f c)) with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · simp only [h, ite_true, h.neg_one_pow]
    push_cast
    rw [← pow_add, ← add_assoc, ← two_mul, pow_succ, pow_mul]
    simp

/-- **Supertrace of a permutation of graded tensor factors.** The product runs over the orbits of
`σ`, and `orbitLength σ c` is the length of the orbit `c`. -/
theorem superTrace_koszulPerm (d : κ → ℕ) (lam : κ → k) (σ : Equiv.Perm O) :
    superTrace (PiTensorProduct.map fun _ : O => parityOp d)
        (koszulPerm k d σ * PiTensorProduct.map fun _ : O => scaleOp lam) =
      ∏ c : Orbit σ,
        superTrace (parityOp d) (scaleOp lam ^ orbitLength σ c) := by
  have hdiag : superTrace (PiTensorProduct.map fun _ : O => parityOp d)
        (koszulPerm k d σ * PiTensorProduct.map fun _ : O => scaleOp lam) =
      ∑ q : O → κ, if q ∘ σ.symm = q then (∏ i, (-1 : k) ^ d (q i)) *
        ((((koszulSign (fun i => Odd (d (q i))) σ : ℤˣ) : ℤ) : k) * ∏ i, lam (q i)) else 0 := by
    unfold superTrace
    rw [LinearMap.trace_eq_matrix_trace k (tensorBasis k κ O), Matrix.trace]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpar : ∀ p : O → κ, PiTensorProduct.map (fun _ : O => parityOp d) (tensorBasis k κ O p) =
        (∏ i, (-1 : k) ^ d (p i)) • tensorBasis k κ O p :=
      map_scaleOp_basis fun a => (-1) ^ d a
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      map_scaleOp_basis, map_smul (koszulPerm k d σ), koszulPerm_basis, smul_smul,
      map_smul (PiTensorProduct.map fun _ : O => parityOp d), hpar, smul_smul,
      map_smul (tensorBasis k κ O).repr, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h
    · have h' : ∀ i, q (σ.symm i) = q i := fun i => congrFun h i
      simp only [Function.comp_apply, h']
      ring
    · ring
  rw [hdiag]
  simp only [superTrace_scaleOp_pow]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  symm
  refine Fintype.sum_of_injective
    (fun f : Orbit σ → κ => fun i => f (Quotient.mk _ i)) ?_ _ _ ?_ ?_
  · intro f f' h
    funext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrFun h x
  · intro q hq
    rw [ite_eq_right]
    intro h
    have hσ : ∀ i, q (σ i) = q i := fun i => by
      have := congrFun h (σ i)
      simpa using this.symm
    refine hq ⟨Quotient.lift q ?_, rfl⟩
    rintro x y ⟨n, rfl⟩
    have hz : ∀ n : ℤ, ∀ i, q ((σ ^ n) i) = q i := by
      intro n
      induction n using Int.induction_on with
      | zero => intro i; simp
      | succ n ih => intro i; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hσ]
      | pred n ih =>
        intro i
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        simpa using (hσ (σ⁻¹ i)).symm
    exact (hz n x).symm
  · intro f
    rw [ite_eq_left, orbit_weight]
    funext i
    have : SameCycle σ (σ.symm i) i := ⟨1, by simp⟩
    exact congrArg f ((mk_eq_iff σ _ _).mpr this)

end Supertrace

section Torus

/-- Degrees of the compactly supported cohomology of `𝔾ₘ`: one line in degree one, one in degree
two. -/
def gmDegree : Fin 2 → ℕ := ![1, 2]

/-- Eigenvalues of the geometric Frobenius on the compactly supported cohomology of `𝔾ₘ`. -/
def gmFrobenius {k : Type u} [CommRing k] (q : k) : Fin 2 → k := ![1, q]

theorem superTrace_gmFrobenius_pow {k : Type u} [CommRing k] (q : k) (m : ℕ) :
    superTrace (parityOp gmDegree) (scaleOp (gmFrobenius q) ^ m) = q ^ m - 1 := by
  rw [superTrace_scaleOp_pow, Fin.sum_univ_two]
  simp [gmDegree, gmFrobenius]
  ring

/-- The supertrace of Frobenius on the cohomology of a product of copies of `𝔾ₘ` whose factors it
permutes by `σ`. -/
theorem superTrace_torus {k : Type u} [CommRing k] {O : Type w} [LinearOrder O] [Fintype O]
    (q : k) (σ : Equiv.Perm O) :
    superTrace (PiTensorProduct.map fun _ : O => parityOp gmDegree)
        (koszulPerm k gmDegree σ * PiTensorProduct.map fun _ : O => scaleOp (gmFrobenius q)) =
      ∏ c : Orbit σ, (q ^ orbitLength σ c - 1) := by
  rw [superTrace_koszulPerm]
  exact Finset.prod_congr rfl fun c _ => superTrace_gmFrobenius_pow q _

/-- The trace multiplier: tensoring `(M, f)` with the cohomology of the torus and with
that of an affine space of dimension `d₀` multiplies the supertrace by
`q ^ d₀ * ∏ (q ^ |c| - 1)`. This factor is nonzero when `q` is nonzero and no positive power of `q`
is `1`. -/
theorem superTrace_torus_multiplier {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {O : Type w} [LinearOrder O] [Fintype O] (γ f : Module.End k M) (q : k)
    (d₀ : ℕ) (σ : Equiv.Perm O) :
    superTrace (TensorProduct.map γ (PiTensorProduct.map fun _ : O => parityOp gmDegree))
        (TensorProduct.map f (q ^ d₀ •
          (koszulPerm k gmDegree σ * PiTensorProduct.map fun _ : O => scaleOp (gmFrobenius q)))) =
      superTrace γ f * (q ^ d₀ * ∏ c : Orbit σ, (q ^ orbitLength σ c - 1)) ∧
    (q ≠ 0 → (∀ m : ℕ, 0 < m → q ^ m ≠ 1) →
      q ^ d₀ * ∏ c : Orbit σ, (q ^ orbitLength σ c - 1) ≠ 0) := by
  have : FiniteDimensional k (PiTensorProduct k fun _ : O => (Fin 2 → k)) :=
    Module.Finite.of_basis (tensorBasis k (Fin 2) O)
  refine ⟨?_, fun hq hpow => mul_ne_zero (pow_ne_zero _ hq) (Finset.prod_ne_zero_iff.mpr fun c _ =>
    sub_ne_zero.mpr (hpow _ (orbitLength_pos σ c)))⟩
  rw [superTrace_tensor, ← superTrace_torus]
  congr 1
  unfold superTrace
  rw [mul_smul_comm, map_smul, smul_eq_mul]

end Torus

section Examples

/-- For two odd factors the exchange has supertrace `q ^ 2 - 1`, while without the Koszul sign the
contribution of the odd line would be `+1`. Here the permutation is one orbit of length two. -/
theorem sample_exchange (q : ℚ) :
    superTrace (PiTensorProduct.map fun _ : Fin 2 => parityOp gmDegree)
        (koszulPerm ℚ gmDegree (Equiv.swap 0 1) *
          PiTensorProduct.map fun _ : Fin 2 => scaleOp (gmFrobenius q)) = q ^ 2 - 1 := by
  rw [superTrace_torus]
  have h : (Finset.univ : Finset (Orbit (Equiv.swap (0 : Fin 2) 1))).val.map
      (orbitLength (Equiv.swap 0 1)) = {2} := by decide
  have h' := congrArg (fun s : Multiset ℕ => (s.map fun m => q ^ m - 1).prod) h
  simpa [Multiset.map_map] using h'

/-- Triality on the four nodes of `D₄`: orbits of length three and one. -/
theorem sample_triality (q : ℚ) :
    superTrace (PiTensorProduct.map fun _ : Fin 4 => parityOp gmDegree)
        (koszulPerm ℚ gmDegree (Equiv.swap 0 1 * Equiv.swap 1 2) *
          PiTensorProduct.map fun _ : Fin 4 => scaleOp (gmFrobenius q)) =
      (q ^ 3 - 1) * (q - 1) := by
  rw [superTrace_torus]
  have h : (Finset.univ : Finset (Orbit
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2))).val.map
      (orbitLength (Equiv.swap 0 1 * Equiv.swap 1 2)) = {3, 1} := by decide
  have h' := congrArg (fun s : Multiset ℕ => (s.map fun m => q ^ m - 1).prod) h
  simpa [Multiset.map_map] using h'

end Examples

end Liuxiv.KoszulPermutationSupertrace
