import Conjectures.Liuxiv.SplittingQuotientJordan
import Conjectures.Liuxiv.RegularRepresentationJordan
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Multiplicative Jordan decomposition in a closed matrix group

Liu 2612.0205v2, Set-up 2.1 (pp. 7–9), Proposition 2.5 Step 3 (p. 16)
and the effective quotient after (25.11) (p. 391).

A positive power puts a parameter value in the base group. For any polynomial
vanishing there, restrict to the powers of this matrix. Separating the
generalized eigenspaces of the shift removes the semisimple component.
Uniqueness on arithmetic progressions then recovers the unipotent component
itself. Faithfulness on the base group detects the final conjugation identity.
-/

namespace Liuxiv.AlgebraicJordanDecomposition

open SemidirectProduct SplittingQuotientJordan EffectiveSplittingAction
open RegularRepresentationJordan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def polynomialFunctions (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Subalgebra K (Module.End K V → K) :=
  Algebra.adjoin K {p | ∃ (v : V) (l : Module.Dual K V), p = fun A => l (A v)}

def ClosedInUnits (B : Set (Module.End K V)) : Prop :=
  ∀ A : Module.End K V, IsUnit A →
    (∀ p ∈ polynomialFunctions K V, (∀ b ∈ B, p b = 0) → p A = 0) → A ∈ B

theorem multiplicative_jordan [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] (A : Module.End K V) (hA : IsUnit A) :
    ∃ S U : Module.End K V, IsUnit S ∧ IsUnit U ∧ A = S * U ∧
      Commute S U ∧ S.IsSemisimple ∧ IsNilpotent (U - 1) := by
  obtain ⟨N, hN, S, hS, hn, hs, ha⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (K := K) (f := A)
  have han := Algebra.commute_of_mem_adjoin_singleton_of_commute hN (Commute.refl A)
  have hsn := (Algebra.commute_of_mem_adjoin_singleton_of_commute hS han.symm).symm
  have hsu : IsUnit S := by
    obtain ⟨a, rfl⟩ := hA
    have hi := (han.units_inv_left.isNilpotent_mul_left hn).isUnit_one_sub
    have he : S = (a : Module.End K V) * (1 - ↑a⁻¹ * N) := by
      rw [mul_sub, mul_one, Units.mul_inv_cancel_left]
      exact (sub_eq_of_eq_add' ha).symm
    exact he.symm ▸ a.isUnit.mul hi
  obtain ⟨s, rfl⟩ := hsu
  let U : Module.End K V := 1 + ↑s⁻¹ * N
  have hu : IsNilpotent (U - 1) := by
    rw [show U - 1 = ↑s⁻¹ * N from add_sub_cancel_left _ _]
    exact hsn.units_inv_left.isNilpotent_mul_left hn
  have hunit : IsUnit U := by
    simpa using hu.neg.isUnit_one_sub
  refine ⟨s, U, s.isUnit, hunit, ?_, ?_, hs, hu⟩
  · rw [ha, add_comm, show U = 1 + ↑s⁻¹ * N from rfl, mul_add, mul_one,
      Units.mul_inv_cancel_left]
  · exact (Commute.one_right _).add_right
      ((Commute.refl (s : Module.End K V)).units_inv_right.mul_right hsn)

private def shift : Module.End K (ℕ → K) where
  toFun a n := a (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sequences whose repeated forward differences eventually vanish. -/
private inductive DiffSeq : (ℕ → K) → Prop
  | zero : DiffSeq 0
  | step (a : ℕ → K) (h : DiffSeq (shift a - a)) : DiffSeq a

private theorem diff_add {a b : ℕ → K} (ha : DiffSeq a) (hb : DiffSeq b) : DiffSeq (a+b) := by
  induction ha generalizing b with
  | zero => rwa [zero_add]
  | step a h ih =>
    cases hb with
    | zero => rw [add_zero]; exact .step a h
    | step b h' =>
      apply DiffSeq.step
      rw [map_add, add_sub_add_comm]
      exact ih h'

private theorem diff_mul {a b : ℕ → K} (ha : DiffSeq a) (hb : DiffSeq b) : DiffSeq (a*b) := by
  induction ha generalizing b with
  | zero => rw [zero_mul]; exact .zero
  | step a _ ih =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | step b h ih' =>
      have he : shift (a*b) - a*b =
          (shift a - a) * (shift b - b) + ((shift a - a) * b + a * (shift b - b)) := by
        rw [show shift (a*b) = shift a * shift b from rfl]
        ring
      exact .step _ (he.symm ▸ diff_add (ih h) (diff_add (ih (.step b h)) ih'))


private theorem diff_const (c : K) : DiffSeq (fun _ => c) := by
  apply DiffSeq.step
  rw [show shift (fun _ => c) = fun _ => c from rfl, sub_self]
  exact .zero

private theorem diff_iter {a : ℕ → K} (ha : DiffSeq a) :
    ∃ n : ℕ, ((shift - 1 : Module.End K (ℕ → K)) ^ n) a = 0 := by
  induction ha with
  | zero => exact ⟨0, map_zero _⟩
  | step a _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, by rw [pow_succ, mul_apply_eq_comp]; exact hn⟩

private theorem const_of_diff_const (a : ℕ → K) (c : K)
    (h : ∀ m, a (m+1) - a m = c) (m : ℕ) : a m = a 0 + m * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sub_eq_iff_eq_add.mp (h m), ih, Nat.cast_succ]
    ring

private theorem periodic_const [CharZero K] (d : ℕ) (hd : 0 < d) (a : ℕ → K)
    (n : ℕ) (ha : ((shift - 1 : Module.End K (ℕ → K)) ^ n) a = 0)
    (hp : ∀ i, a (i+d) = a i) (m : ℕ) : a m = a 0 := by
  induction n generalizing a m with
  | zero =>
    rw [pow_zero] at ha
    change a = 0 at ha
    rw [ha]; rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at ha
    let b := shift a - a
    have hb (i : ℕ) : b (i+d) = b i := by
      change a (i+d+1) - a (i+d) = a (i+1) - a i
      rw [show i+d+1 = i+1+d by omega, hp, hp]
    have eq := const_of_diff_const a (b 0) (ih b ha hb)
    have hz : (d : K) * b 0 = 0 := by
      have he := hp 0
      rw [zero_add, eq d] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
    rw [eq m, (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hd.ne'), mul_zero, add_zero]

private theorem shift_pow (n : ℕ) (a : ℕ → K) (j : ℕ) :
    ((shift : Module.End K (ℕ → K)) ^ n) a j = a (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ n) a (j+1) = _
    rw [ih, show j+1+n = j+(n+1) by omega]

private theorem diff_sparse [CharZero K] (d : ℕ) (hd : 0 < d) (a : ℕ → K)
    (n : ℕ) (ha : ((shift - 1 : Module.End K (ℕ → K)) ^ n) a = 0)
    (hz : ∀ i, a (d*i) = 0) (m : ℕ) : a m = 0 := by
  induction n generalizing a m with
  | zero =>
    rw [pow_zero] at ha
    change a = 0 at ha
    rw [ha]; rfl
  | succ n ih =>
    let D : Module.End K (ℕ → K) := shift - 1
    let L : Module.End K (ℕ → K) := shift ^ d - 1
    have hcomm : Commute (D ^ n) L :=
      (((Commute.refl shift).pow_right d).sub_left (Commute.one_left _)
        |>.sub_right (Commute.one_right _)).pow_left n
    have hzero : (D ^ n) (L a) = 0 := by
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp]
      have hb : D ((D ^ n) a) = 0 := by
        rw [← mul_apply_eq_comp, ← pow_succ']
        exact ha
      have he : shift ((D ^ n) a) = (D ^ n) a := sub_eq_zero.mp hb
      have hpow (r : ℕ) : (shift ^ r) ((D ^ n) a) = (D ^ n) a := by
        induction r with
        | zero => rfl
        | succ r hr => rw [pow_succ', mul_apply_eq_comp, hr, he]
      exact sub_eq_zero.mpr (hpow d)
    have hstep (i : ℕ) : L a i = a (i+d) - a i := by
      change (shift ^ d) a i - a i = _
      rw [shift_pow]
    have hL (i : ℕ) : L a (d*i) = 0 := by
      rw [hstep, ← Nat.mul_succ, hz, hz, sub_self]
    have hp (i : ℕ) : a (i+d) = a i := sub_eq_zero.mp ((hstep i).symm.trans (ih _ hzero hL i))
    rw [periodic_const d hd a (n+1) ha hp m]
    simpa using hz 0


/-- Separate the semisimple exponent and the unipotent exponent. Different
terms are allowed to have the same frequency. -/
private def Mixed (a : ℕ → ℕ → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → K) (f : I → ℕ → K),
    (∀ i, c i ≠ 0) ∧ (∀ i, DiffSeq (f i)) ∧ ∀ n m, a n m = ∑ i, c i ^ n * f i m

private theorem term_mixed (c : K) (hc : c ≠ 0) {f : ℕ → K} (hf : DiffSeq f) :
    Mixed (fun n m => c ^ n * f m) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => f, fun _ => hc, fun _ => hf, by simp⟩

private theorem mixed_const (x : K) : Mixed (fun _ _ => x) := by
  simpa using term_mixed 1 one_ne_zero (diff_const x)

private theorem mixed_add {a b : ℕ → ℕ → K} (ha : Mixed a) (hb : Mixed b) :
    Mixed (fun n m => a n m + b n m) := by
  obtain ⟨I, _, c, f, hc, hf, he⟩ := ha
  obtain ⟨J, _, d, g, hd, hg, he'⟩ := hb
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d, Sum.elim f g, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact hc i
    · exact hd j
  · rintro (i|j)
    · exact hf i
    · exact hg j
  · intro n m
    simp only [he, he', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem mixed_mul {a b : ℕ → ℕ → K} (ha : Mixed a) (hb : Mixed b) :
    Mixed (fun n m => a n m * b n m) := by
  obtain ⟨I, _, c, f, hc, hf, he⟩ := ha
  obtain ⟨J, _, d, g, hd, hg, he'⟩ := hb
  refine ⟨I × J, inferInstance, fun z => c z.1 * d z.2, fun z => f z.1 * g z.2,
    fun z => mul_ne_zero (hc z.1) (hd z.2), fun z => diff_mul (hf z.1) (hg z.2), ?_⟩
  intro n m
  simp only [he, he', Fintype.sum_prod_type, Finset.sum_mul_sum, mul_pow, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

private theorem gen_mem (c : K) {f : ℕ → K} (h : DiffSeq f) :
    (fun n => c ^ n * f n) ∈ shift.maxGenEigenspace c := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact Submodule.zero_mem _
  | step f _ ih =>
    rw [Module.End.mem_maxGenEigenspace] at ih ⊢
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, ?_⟩
    have he : ((shift - c • 1 : Module.End K (ℕ → K))) (fun n => c ^ n * f n) =
        c • (fun n => c ^ n * (shift f - f) n) := by
      funext n
      change c ^ (n+1) * f (n+1) - c * (c ^ n * f n) = c * (c ^ n * (f (n+1) - f n))
      ring
    rw [pow_succ, mul_apply_eq_comp, he, map_smul, hk, smul_zero]

private theorem diff_sum {I : Type*} (s : Finset I) (f : I → ℕ → K) (h : ∀ i, DiffSeq (f i)) :
    DiffSeq (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact diff_add (h a) ih

private theorem mixed_at_zero {a : ℕ → ℕ → K} (ha : Mixed a) : DiffSeq (a 0) := by
  obtain ⟨I, _, c, f, _, hf, he⟩ := ha
  have h : a 0 = ∑ i, f i := by ext m; simp [he, Finset.sum_apply]
  rw [h]
  exact diff_sum _ f hf

private theorem mixed_diagonal {a : ℕ → ℕ → K} (ha : Mixed a) (h : ∀ i, a i i = 0)
    (m : ℕ) : a 0 m = 0 := by
  classical
  obtain ⟨I, _, c, f, hc, hf, he⟩ := ha
  let s := Finset.univ.image c
  let g (b : K) := ∑ i ∈ Finset.univ with c i = b, f i
  let v (b : K) := fun n : ℕ => b ^ n * g b n
  have hsum (n j : ℕ) : a n j = ∑ b ∈ s, b ^ n * g b j := by
    rw [he, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := s) (g := c) (fun i hi => Finset.mem_image_of_mem c hi)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hz : ∑ b ∈ s, v b = 0 := by
    ext n
    rw [Finset.sum_apply]
    exact (hsum n n).symm.trans (h n)
  have hv := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (Module.End.independent_maxGenEigenspace (shift : Module.End K (ℕ → K))) s v
    (fun b _ => gen_mem b (diff_sum _ f hf)) hz
  rw [hsum]
  apply Finset.sum_eq_zero
  intro b hb
  have hne : b ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact hc i
  have hm : b ^ m * g b m = 0 := congrFun (hv b hb) m
  rw [(mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hne), mul_zero]


private theorem unip_diff (U : Module.End K V) (hu : IsNilpotent (U - 1))
    (v : V) (l : Module.Dual K V) : DiffSeq (fun m => l ((U ^ m) v)) := by
  obtain ⟨n, hn⟩ := hu
  have hv : ((U - 1)^n) v = 0 := by rw [hn]; rfl
  clear hn
  induction n generalizing v with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hv
    simp only [hv, map_zero]
    exact .zero
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hv
    apply DiffSeq.step
    convert ih _ hv using 1
    funext i
    change l ((U ^ (i+1)) v) - l ((U ^ i) v) = _
    rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub, map_sub]

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

omit [CharZero K] in

private theorem mixed_coeff (S U : Module.End K V)
    (hS : IsUnit S) (hs : S.IsSemisimple) (hu : IsNilpotent (U - 1))
    (v : V) (l : Module.Dual K V) :
    Mixed (fun n m => l ((U ^ m) ((S ^ n) v))) := by
  have hv : v ∈ ⨆ c, S.eigenspace c := by rw [hs.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun x =>
    Mixed (fun n m => l ((U ^ m) ((S ^ n) x)))) hv ?_ ?_ ?_
  · intro c x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    by_cases hc : c = 0
    · have hz : x = 0 := ((Module.End.isUnit_iff _).mp hS).1 (by rw [hx, hc, zero_smul, map_zero])
      simp only [hz, map_zero]
      exact mixed_const 0
    have he (n : ℕ) : (S ^ n) x = c ^ n • x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, pow_succ']
    simp only [he, map_smul, smul_eq_mul]
    exact term_mixed c hc (unip_diff U hu x l)
  · simp only [map_zero]
    exact mixed_const 0
  · intro x y h g
    simp only [map_add]
    exact mixed_add h g

omit [CharZero K] in
private theorem mixed_poly (S U : Module.End K V)
    (hS : IsUnit S) (hs : S.IsSemisimple) (hu : IsNilpotent (U - 1))
    (p : Module.End K V → K) (hp : p ∈ polynomialFunctions K V) :
    Mixed (fun n m => p (U ^ m * S ^ n)) := by
  refine Algebra.adjoin_induction (p := fun q _ => Mixed (fun n m => q (U ^ m * S ^ n)))
    ?_ mixed_const (fun _ _ _ _ => mixed_add) (fun _ _ _ _ => mixed_mul) hp
  rintro _ ⟨v, l, rfl⟩
  exact mixed_coeff S U hS hs hu v l

theorem unipotent_in_power_closure (S U : Module.End K V)
    (hS : IsUnit S) (hs : S.IsSemisimple) (hu : IsNilpotent (U - 1)) (hc : Commute S U)
    (d : ℕ) (hd : 0 < d) (p : Module.End K V → K)
    (hp : p ∈ polynomialFunctions K V) (hz : ∀ n : ℕ, p ((S * U) ^ (d * n)) = 0) :
    ∀ m : ℕ, p (U ^ m) = 0 := by
  have hun : IsNilpotent (U ^ d - 1) := by
    rw [← geom_sum_mul]
    exact (Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl U).pow_left i).sub_right (Commute.one_right _)).isNilpotent_mul_left hu
  have ha := mixed_poly (S ^ d) (U ^ d) (hS.pow d) (hs.pow d) hun p hp
  have he (i : ℕ) : p ((U ^ d) ^ i * (S ^ d) ^ i) = 0 := by
    rw [← pow_mul, ← pow_mul, ← hc.symm.mul_pow, hc.symm.eq, hz]
  have hm (m : ℕ) : p (U ^ (d*m)) = 0 := by
    simpa only [pow_zero, mul_one, pow_mul] using mixed_diagonal ha he m
  have hf : DiffSeq (fun m => p (U ^ m)) := by
    simpa only [pow_zero, mul_one] using mixed_at_zero (mixed_poly S U hS hs hu p hp)
  obtain ⟨n, hn⟩ := diff_iter hf
  exact diff_sparse d hd _ n hn hm


variable {H Δ : Type*} [Group H] [Group Δ] {τ : Δ →* MulAut H}
  (R : (H ⋊[τ] Δ) →* Module.End K V)

theorem jordan_of_right_pow (x : H ⋊[τ] Δ) (d : ℕ) (hd : 0 < d)
    (hx : x.right ^ d = 1) (hi : Function.Injective (R.comp inl))
    (hz : ClosedInUnits (Set.range (R.comp inl))) :
    ∃ s : H ⋊[τ] Δ, ∃ u : H, IsJordan R x s u := by
  obtain ⟨S, U, hS, hU, he, hc, hs, hu⟩ :=
    multiplicative_jordan (R x) (IsUnit.map R (Group.isUnit x))
  have hp (n : ℕ) : (S * U) ^ (d*n) ∈ Set.range (R.comp inl) := by
    rw [← he, ← map_pow]
    let y := x ^ (d*n)
    have hy : y.right = 1 := by
      change rightHom (x ^ (d*n)) = 1
      rw [map_pow, pow_mul]
      exact (congrArg (fun z => z ^ n) hx).trans (one_pow n)
    exact ⟨y.left, congrArg R (show inl y.left = y from SemidirectProduct.ext rfl hy.symm)⟩
  have hmem : U ∈ Set.range (R.comp inl) := by
    apply hz U hU
    intro p h hp'
    simpa only [pow_one] using
      unipotent_in_power_closure S U hS hs hu hc d hd p h (fun n => hp' _ (hp n)) 1
  obtain ⟨u, heu⟩ := hmem
  change R (inl u) = U at heu
  let s := x * (inl u)⁻¹
  have hsu : x = s * inl u := (inv_mul_cancel_right x (inl u)).symm
  have hRs : R s = S := by
    apply hU.mul_left_inj.mp
    rw [← heu, ← map_mul, ← hsu, heu, he]
  refine ⟨s, u, hsu, ?_, hRs.symm ▸ hs, heu.symm ▸ hu⟩
  let y := s * inl u * s⁻¹
  have hy : inl y.left = y := by
    ext
    · rfl
    · simp [y]
  have hleft : y.left = u := by
    apply hi
    change R (inl y.left) = R (inl u)
    rw [hy]
    dsimp [y]
    rw [map_mul, map_mul, hRs, heu, hc.eq, ← hRs, mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  rw [hleft] at hy
  exact mul_inv_eq_iff_eq_mul.mp hy.symm

theorem hasJordan_of_closed [Finite Δ] (hi : Function.Injective (R.comp inl))
    (hz : ClosedInUnits (Set.range (R.comp inl))) : HasJordan R := by
  intro x
  exact jordan_of_right_pow R x (orderOf x.right) (orderOf_pos _) (pow_orderOf_eq_one _) hi hz

theorem effective_jordan [Finite Δ] {V' : Type*}
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (T : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End K V')
    (hi : Function.Injective (R.comp inl)) (hi' : Function.Injective (T.comp inl))
    (hz : ClosedInUnits (Set.range (R.comp inl)))
    (hr : RegularOver (R.comp inl) (T.comp inl))
    (ht : RegularOver (T.comp inl) (R.comp inl)) :
    ∃ h : HasJordan R, ∃ h' : HasJordan T, ∀ x,
      ssPart T h' (projection τ x) = projection τ (ssPart R h x) := by
  have hs (a : H) : (R (inl a)).IsSemisimple ↔ (T (inl a)).IsSemisimple :=
    ⟨(jordan_transport _ _ hr a).1, (jordan_transport _ _ ht a).1⟩
  have hu (a : H) := (jordan_transport _ _ hr a).2
  have h := hasJordan_of_closed R hi hz
  exact ⟨h, hasJordan_project R T hs hu h, ssPart_quotient R T hs hu h hi'⟩

end Liuxiv.AlgebraicJordanDecomposition
