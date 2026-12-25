import Conjectures.Bsd.ShaAvJetsComplete.M09c2OpControl

/-!
Pure-germ spectator port and `Op.inflate` laws on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Port,PortCoeff}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace OpAlg

/-! ## Finite-level `Port` helpers -/

private lemma port_fiber_refl {S A : Type*} (x : Port S A) (s : S) : x.Fiber s s := x.put_get s

private lemma port_fiber_put {S A : Type*} (x : Port S A) (s : S) (a : A) :
    x.Fiber s (x.put s a) := by
  simp only [Port.Fiber, x.get_put]

private lemma port_fiber_eq_iff {S A : Type*} (x : Port S A) {s t : S} (h : x.Fiber s t) :
    x.get s = x.get t ↔ s = t := by
  constructor
  · intro hg; rw [← x.put_get s, hg, h]
  · intro hst; subst hst; rfl

private lemma port_fiber_trans {S A : Type*} (x : Port S A) {s u t : S}
    (h1 : x.Fiber s u) (h2 : x.Fiber u t) : x.Fiber s t := by
  simp only [Port.Fiber] at h1 h2 ⊢
  rw [← h2, ← h1, x.put_put, x.get_put]

private lemma port_fiber_symm {S A : Type*} (x : Port S A) {s t : S}
    (h : x.Fiber s t) : x.Fiber t s := by
  simp only [Port.Fiber] at h ⊢
  rw [← h, x.put_put, x.put_get]

private lemma port_surject {S A : Type*} [Nonempty S] (x : Port S A) (a : A) :
    ∃ s : S, x.get s = a := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  exact ⟨x.put s0 a, x.get_put s0 a⟩

private lemma port_vary_zero {S A R : Type*} [Zero R] (x : Port S A) :
    x.vary (fun _ => (0 : Matrix A A R)) = 0 := by
  ext s t; simp [Port.vary]

private lemma port_vary_one {S A R : Type*} [Zero R] [One R] [DecidableEq S] [DecidableEq A]
    (x : Port S A) : x.vary (fun _ => (1 : Matrix A A R)) = 1 := by
  ext s t
  simp only [Port.vary, Matrix.of_apply, Matrix.one_apply]
  by_cases hf : x.Fiber s t
  · rw [if_pos hf]
    by_cases hg : x.get s = x.get t
    · rw [if_pos hg, if_pos ((port_fiber_eq_iff x hf).mp hg)]
    · rw [if_neg hg, if_neg (fun h => hg (congrArg x.get h))]
  · rw [if_neg hf, if_neg (fun h => hf (by subst h; exact port_fiber_refl x s))]

private lemma port_vary_add {S A R : Type*} [AddZeroClass R] (x : Port S A)
    (M N : Matrix A A R) : x.infM (M + N) = x.infM M + x.infM N := by
  ext s t
  simp only [Port.infM, Port.vary, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma port_vary_diagonal {S A R : Type*} [Zero R] [DecidableEq S] [DecidableEq A]
    (x : Port S A) (d : A → R) :
    x.infM (Matrix.diagonal d) = Matrix.diagonal (fun s => d (x.get s)) := by
  ext s t
  simp only [Port.infM, Port.vary, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hf : x.Fiber s t
  · rw [if_pos hf]
    by_cases hg : x.get s = x.get t
    · rw [if_pos hg, if_pos ((port_fiber_eq_iff x hf).mp hg)]
    · rw [if_neg hg, if_neg (fun h => hg (congrArg x.get h))]
  · rw [if_neg hf, if_neg (fun h => hf (by subst h; exact port_fiber_refl x s))]

private lemma port_vary_map {S A R T : Type*} [Zero R] [Zero T] (x : Port S A)
    (M : Matrix A A R) (f : R → T) (hf0 : f 0 = 0) :
    (x.infM M).map f = x.infM (M.map f) := by
  ext s t
  simp only [Port.infM, Port.vary, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [hf0]

private lemma port_infM_mul {S A R : Type*} [Semiring R] [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (x : Port S A) (M N : Matrix A A R) :
    x.infM (M * N) = x.infM M * x.infM N := by
  ext s t
  simp only [Port.infM, Port.vary, Matrix.of_apply, Matrix.mul_apply]
  by_cases hf : x.Fiber s t
  · rw [if_pos hf]
    have hsum : ∑ u : S, (if x.Fiber s u then M (x.get s) (x.get u) else 0) *
        (if x.Fiber u t then N (x.get u) (x.get t) else 0) =
        ∑ u ∈ Finset.univ.filter (fun u => x.Fiber s u),
          M (x.get s) (x.get u) * N (x.get u) (x.get t) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : x.Fiber s u
      · have hut : x.Fiber u t := port_fiber_trans x (port_fiber_symm x hu) hf
        simp [hu, hut]
      · simp [hu]
    rw [hsum]
    refine (Finset.sum_bij (fun a _ => x.put s a) ?_ ?_ ?_ ?_)
    · intro a _; simp [port_fiber_put]
    · intro a _ b _ h
      have := congrArg x.get h; simpa [x.get_put] using this
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact ⟨x.get u, Finset.mem_univ _, hu.2⟩
    · intro a _; simp [x.get_put]
  · rw [if_neg hf]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : x.Fiber s u
    · by_cases h2 : x.Fiber u t
      · exact (hf (port_fiber_trans x h1 h2)).elim
      · simp [h1, h2]
    · simp [h1]

private def port_infHom {S A R : Type*} [Semiring R] [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (x : Port S A) : Matrix A A R →+* Matrix S S R where
  toFun := x.infM
  map_zero' := port_vary_zero x
  map_one' := port_vary_one x
  map_add' := port_vary_add x
  map_mul' := port_infM_mul x

lemma port_card_get {S A : Type*} (x : Port S A) (p : A → Prop) :
    Nat.card {s // p (x.get s)} * Nat.card A = Nat.card {a // p a} * Nat.card S := by
  let e : {s // p (x.get s)} × A ≃ {a // p a} × S :=
    { toFun := fun (⟨s, hs⟩, a) => (⟨x.get s, hs⟩, x.put s a)
      invFun := fun (⟨a, ha⟩, s) => (⟨x.put s a, by rw [x.get_put]; exact ha⟩, x.get s)
      left_inv := by rintro ⟨⟨s, _⟩, a⟩; simp [x.put_put, x.put_get, x.get_put]
      right_inv := by rintro ⟨⟨a, _⟩, s⟩; simp [x.get_put, x.put_put, x.put_get] }
  simpa only [Nat.card_prod] using Nat.card_congr e

open Matrix Matrix.TransvectionStruct in
lemma port_rank_infM {S A K : Type*} [Field K] [Fintype S] [Fintype A]
    (x : Port S A) (M : Matrix A A K) :
    (x.infM M).rank * Nat.card A = M.rank * Nat.card S := by
  classical
  obtain ⟨l, r, d, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (l.map toMatrix).prod.det := by simp
  have hd' (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (x.infM (l.map toMatrix).prod).det :=
    (isUnit_iff_isUnit_det _).mp (((isUnit_iff_isUnit_det _).mpr (hd l)).map (port_infHom x))
  rw [e, port_infM_mul, port_infM_mul,
    rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r),
    rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l),
    port_vary_diagonal, rank_diagonal, rank_diagonal]
  simpa only [Nat.card_eq_fintype_card] using port_card_get x (d · ≠ 0)

lemma port_all_infM_iff {S A R : Type*} [Zero R] [Nonempty S] (x : Port S A)
    (p : R → Prop) (hp : p 0) (M : Matrix A A R) :
    (∀ i j, p (x.infM M i j)) ↔ ∀ i j, p (M i j) := by
  constructor
  · intro h i j
    obtain ⟨s, rfl⟩ := port_surject x i
    simpa only [Port.infM, Port.vary, Matrix.of_apply, port_fiber_put, ite_true, x.get_put] using
      h s (x.put s j)
  · intro h i j
    classical
    simp only [Port.infM, Port.vary, Matrix.of_apply]
    split_ifs
    · apply h
    · exact hp

/-! ## Joint representation for `Op.inflate` -/

lemma inflate_repr {S A : Obj.{0}} {K G : Type} [Field K] [hS : HIdx S] [hA : HIdx A]
    (x : HP S A) (M : Op A K G) :
    ∃ (j : Stage) (α β : Sample → Type)
      (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
      (fA : ∀ k, Fintype (β k)) (dA : ∀ k, DecidableEq (β k))
      (xv : ∀ k, Port (α k) (β k))
      (mv : ∀ k, Matrix (β k) (β k) (MonoidAlgebra K G)),
      S.token = g j α ∧ A.token = g j β ∧
      payload hS.idxFin = pay j fS ∧ payload hS.idxDec = pay j dS ∧
      payload hA.idxFin = pay j fA ∧ payload hA.idxDec = pay j dA ∧
      payload x = pay j xv ∧ payload M = pay j mv := by
  obtain ⟨j0, α0, β0, hS0, hA0⟩ := obj_pair_tok S A
  have hFS0 : (FintObj S).token = g j0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hDS0 : (DecEqObj S).token = g j0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hFA0 : (FintObj A).token = g j0 (fun k => Fintype (β0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hA0]; rfl
  have hDA0 : (DecEqObj A).token = g j0 (fun k => DecidableEq (β0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hA0]; rfl
  have hP0 : (HP S A).token = g j0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  have hM0 : (opObj A K G).token = g j0 (fun k => Matrix (β0 k) (β0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hA0]; rfl
  obtain ⟨r1, fS, hfS⟩ := exists_pay ((tok_payload hS.idxFin).trans hFS0)
  obtain ⟨r2, dS, hdS⟩ := exists_pay ((tok_payload hS.idxDec).trans (hDS0.trans (g_reidx r1 _).symm))
  let r12 := r1.comp r2
  obtain ⟨r3, fA, hfA⟩ := exists_pay ((tok_payload hA.idxFin).trans (hFA0.trans (g_reidx r12 _).symm))
  let r123 := r12.comp r3
  obtain ⟨r4, dA, hdA⟩ := exists_pay ((tok_payload hA.idxDec).trans (hDA0.trans (g_reidx r123 _).symm))
  let r1234 := r123.comp r4
  obtain ⟨r5, xv, hxv⟩ := exists_pay ((tok_payload x).trans (hP0.trans (g_reidx r1234 _).symm))
  let r12345 := r1234.comp r5
  obtain ⟨r6, mv, hmv⟩ := exists_pay ((tok_payload M).trans (hM0.trans (g_reidx r12345 _).symm))
  let r := r12345.comp r6
  refine ⟨r6.stage, fun k => α0 (r k), fun k => β0 (r k),
    fun k => fS (r2 (r3 (r4 (r5 (r6 k))))),
    fun k => dS (r3 (r4 (r5 (r6 k)))),
    fun k => fA (r4 (r5 (r6 k))),
    fun k => dA (r5 (r6 k)),
    fun k => xv (r6 k), mv,
    hS0.trans (g_reidx r α0).symm,
    hA0.trans (g_reidx r β0).symm,
    hfS.symm.trans (pay_reidx (r2.comp (r3.comp (r4.comp (r5.comp r6)))) fS).symm,
    hdS.symm.trans (pay_reidx (r3.comp (r4.comp (r5.comp r6))) dS).symm,
    hfA.symm.trans (pay_reidx (r4.comp (r5.comp r6)) fA).symm,
    hdA.symm.trans (pay_reidx (r5.comp r6) dA).symm,
    hxv.symm.trans (pay_reidx r6 xv).symm,
    hmv.symm⟩

lemma inflate_repr2 {S A : Obj.{0}} {K G : Type} [Field K] [hS : HIdx S] [hA : HIdx A]
    (x : HP S A) (M N : Op A K G) :
    ∃ (j : Stage) (α β : Sample → Type)
      (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
      (fA : ∀ k, Fintype (β k)) (dA : ∀ k, DecidableEq (β k))
      (xv : ∀ k, Port (α k) (β k))
      (mv nv : ∀ k, Matrix (β k) (β k) (MonoidAlgebra K G)),
      S.token = g j α ∧ A.token = g j β ∧
      payload hS.idxFin = pay j fS ∧ payload hS.idxDec = pay j dS ∧
      payload hA.idxFin = pay j fA ∧ payload hA.idxDec = pay j dA ∧
      payload x = pay j xv ∧ payload M = pay j mv ∧ payload N = pay j nv := by
  obtain ⟨j1, α1, β1, fS1, dS1, fA1, dA1, xv1, mv1, hS1, hA1, hfS1, hdS1, hfA1, hdA1, hX1, hM1⟩ :=
    inflate_repr x M
  have hN0 : (opObj A K G).token = g j1 (fun k => Matrix (β1 k) (β1 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hA1]; rfl
  obtain ⟨r, nv, hnv⟩ := exists_pay ((tok_payload N).trans hN0)
  exact ⟨r.stage, fun k => α1 (r k), fun k => β1 (r k),
    fun k => fS1 (r k), fun k => dS1 (r k), fun k => fA1 (r k), fun k => dA1 (r k),
    fun k => xv1 (r k), fun k => mv1 (r k), nv,
    hS1.trans (g_reidx r α1).symm, hA1.trans (g_reidx r β1).symm,
    hfS1.trans (pay_reidx r fS1).symm, hdS1.trans (pay_reidx r dS1).symm,
    hfA1.trans (pay_reidx r fA1).symm, hdA1.trans (pay_reidx r dA1).symm,
    hX1.trans (pay_reidx r xv1).symm, hM1.trans (pay_reidx r mv1).symm, hnv.symm⟩

/-! ## Predicate and ring-hom properties of `Op.inflate` -/

section Predicates

variable {S A : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] [HIdx A] (x : HP S A)

private lemma nonempty_ev [hs : Nonempty S] {j : Stage} {α : Sample → Type}
    (hSt : S.token = g j α) : ∀ᶠ k in base j, Nonempty (α k) := by
  obtain ⟨s⟩ := hs
  obtain ⟨r, sv, _⟩ := exists_pay ((tok_payload s).trans hSt)
  rw [← eventually_reidx_iff r (fun k => Nonempty (α k))]
  exact Eventually.of_forall fun k => ⟨sv k⟩

lemma inflate_supported [Nonempty S] (M : Op A K G) (t : Set G) :
    (Op.inflate x M).Supported t ↔ M.Supported t := by
  obtain ⟨j, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ := inflate_repr x M
  rw [OpExt.supported_iff_pay t hSt (OpExt.inflate_pay hSt hAt hX hM),
      OpExt.supported_iff_pay t hAt hM]
  refine Filter.eventually_congr ((nonempty_ev hSt).mono fun k hne => ?_)
  letI := hne
  exact port_all_infM_iff (xv k) (fun m => ∀ g, m.coeff g ≠ 0 → g ∈ t) (by simp) (mv k)

lemma inflate_integral [Nonempty S] (M : Op A K G) :
    (Op.inflate x M).Integral ↔ M.Integral := by
  obtain ⟨j, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ := inflate_repr x M
  rw [OpExt.integral_iff_pay hSt (OpExt.inflate_pay hSt hAt hX hM),
      OpExt.integral_iff_pay hAt hM]
  refine Filter.eventually_congr ((nonempty_ev hSt).mono fun k hne => ?_)
  letI := hne
  exact port_all_infM_iff (xv k) (fun m => ∀ g, IsIntegral ℤ (m.coeff g))
    (by simp [isIntegral_zero]) (mv k)

lemma inflate_integralAt [Nonempty S] {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (Op.inflate x M).IntegralAt v ↔ M.IntegralAt v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ := inflate_repr x M
  rw [OpExt.integralAt_iff_pay v hSt (OpExt.inflate_pay hSt hAt hX hM),
      OpExt.integralAt_iff_pay v hAt hM]
  refine Filter.eventually_congr ((nonempty_ev hSt).mono fun k hne => ?_)
  letI := hne
  exact port_all_infM_iff (xv k) (fun m => ∀ g, ‖v (m.coeff g)‖ ≤ 1) (by simp) (mv k)

lemma logHouse_inflate [NumberField K] [Nonempty S] (M : Op A K G) :
    (Op.inflate x M).logHouse = M.logHouse := by
  obtain ⟨j, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ := inflate_repr x M
  rw [OpExt.logHouse_eq_pay hSt (OpExt.inflate_pay hSt hAt hX hM),
      OpExt.logHouse_eq_pay hAt hM]
  refine germ_eq_iff.mpr ((nonempty_ev hSt).mono fun k hne => ?_)
  letI := hne
  congr 1; ext c; constructor <;> rintro ⟨hc, h⟩ <;> refine ⟨hc, ?_⟩
  · exact (port_all_infM_iff (xv k)
      (fun m => ∀ g (v : Arch K), ‖v (m.coeff g)‖ ≤ Real.exp c)
      (by simp [Real.exp_nonneg]) (mv k)).mp h
  · exact (port_all_infM_iff (xv k)
      (fun m => ∀ g (v : Arch K), ‖v (m.coeff g)‖ ≤ Real.exp c)
      (by simp [Real.exp_nonneg]) (mv k)).mpr h

lemma cost_inflate [NumberField K] [Nonempty S] (n : Hy ℕ) (M : Op A K G) :
    (Op.inflate x M).cost n = M.cost n := by
  simp [Op.cost, logHouse_inflate]

lemma inflate_finiteSupport [Nonempty S] (M : Op A K G) :
    (Op.inflate x M).FiniteSupport ↔ M.FiniteSupport := by
  simp [Op.FiniteSupport, inflate_supported]

lemma inflate_good [NumberField K] [Nonempty S] (n : Hy ℕ) (M : Op A K G) :
    (Op.inflate x M).Good n ↔ M.Good n := by
  constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩
  · exact (inflate_finiteSupport x M).mp a
  · exact (inflate_integral x M).mp b
  · rwa [logHouse_inflate] at c
  · exact (inflate_finiteSupport x M).mpr a
  · exact (inflate_integral x M).mpr b
  · rwa [logHouse_inflate]

lemma inflate_local [Nonempty S] {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (Op.inflate x M).Local v ↔ M.Local v := by
  constructor <;> rintro ⟨a, b⟩ <;> refine ⟨?_, ?_⟩
  · exact (inflate_finiteSupport x M).mp a
  · exact (inflate_integralAt x v M).mp b
  · exact (inflate_finiteSupport x M).mpr a
  · exact (inflate_integralAt x v M).mpr b

lemma inflate_pure [Group G] [Nonempty S] (M : Op A K G) :
    (Op.inflate x M).Pure ↔ M.Pure :=
  inflate_supported x M {1}

end Predicates

section RingLaws

variable {S A : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] [HIdx A] (x : HP S A)

lemma inflate_mul (M N : Op A K G) :
    Op.inflate x (M * N) = Op.inflate x M * Op.inflate x N := by
  obtain ⟨j, α, β, fS, dS, fA, dA, xv, mv, nv, hSt, hAt, hfS, hdS, hfA, hdA, hX, hM, hN⟩ :=
    inflate_repr2 x M N
  refine op_eq_of_pay
    (OpExt.inflate_pay hSt hAt hX (OpExt.mul_pay hAt hfA hdA hM hN))
    (OpExt.mul_pay hSt hfS hdS (OpExt.inflate_pay hSt hAt hX hM)
      (OpExt.inflate_pay hSt hAt hX hN)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fS k; letI := dS k; letI := fA k; letI := dA k
  exact port_infM_mul (xv k) (mv k) (nv k)

lemma inflate_one : Op.inflate x (1 : Op A K G) = 1 := by
  obtain ⟨j, α, β, _, dS, _, dA, xv, _, hSt, hAt, _, hdS, _, hdA, hX, _⟩ :=
    inflate_repr x (0 : Op A K G)
  refine op_eq_of_pay (OpExt.inflate_pay hSt hAt hX (OpExt.one_pay hAt hdA))
    (OpExt.one_pay hSt hdS) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dS k; letI := dA k
  exact port_vary_one (xv k)

lemma inflate_zero : Op.inflate x (0 : Op A K G) = 0 := by
  obtain ⟨j, α, β, _, _, _, _, xv, _, hSt, hAt, _, _, _, _, hX, _⟩ :=
    inflate_repr x (0 : Op A K G)
  refine op_eq_of_pay (OpExt.inflate_pay hSt hAt hX (OpExt.zero_pay hAt))
    (OpExt.zero_pay hSt) ?_
  refine Eventually.of_forall fun k => port_vary_zero (xv k)

lemma inflate_add (M N : Op A K G) :
    Op.inflate x (M + N) = Op.inflate x M + Op.inflate x N := by
  obtain ⟨j, α, β, _, _, _, _, xv, mv, nv, hSt, hAt, _, _, _, _, hX, hM, hN⟩ :=
    inflate_repr2 x M N
  refine op_eq_of_pay
    (OpExt.inflate_pay hSt hAt hX (OpExt.add_pay hAt hM hN))
    (OpExt.add_pay hSt (OpExt.inflate_pay hSt hAt hX hM) (OpExt.inflate_pay hSt hAt hX hN)) ?_
  refine Eventually.of_forall fun k => port_vary_add (xv k) (mv k) (nv k)

def inflateHom : Op A K G →+* Op S K G where
  toFun := Op.inflate x
  map_mul' := inflate_mul x
  map_one' := inflate_one x
  map_zero' := inflate_zero x
  map_add' := inflate_add x

lemma inflate_sub (M N : Op A K G) :
    Op.inflate x (M - N) = Op.inflate x M - Op.inflate x N :=
  map_sub (inflateHom x) M N

lemma inflate_neg (M : Op A K G) :
    Op.inflate x (-M) = -Op.inflate x M :=
  map_neg (inflateHom x) M

lemma inflate_sum {ι : Type*} (s : Finset ι) (M : ι → Op A K G) :
    Op.inflate x (∑ i ∈ s, M i) = ∑ i ∈ s, Op.inflate x (M i) :=
  map_sum (inflateHom x) M s

lemma inflate_isUnit {M : Op A K G} (h : IsUnit M) : IsUnit (Op.inflate x M) :=
  h.map (inflateHom x)

lemma inflate_inverse {M : Op A K G} (h : IsUnit M) :
    Op.inflate x (Ring.inverse M) = Ring.inverse (Op.inflate x M) :=
  map_inverse (inflateHom x) h

lemma inflate_gate (g₀ : G) : Op.inflate x (Op.gate (K := K) g₀) = Op.gate g₀ := by
  obtain ⟨j, α, β, _, dS, _, dA, xv, _, hSt, hAt, _, hdS, _, hdA, hX, _⟩ :=
    inflate_repr x (0 : Op A K G)
  refine op_eq_of_pay (OpExt.inflate_pay hSt hAt hX (OpExt.gate_pay hAt hdA g₀))
    (OpExt.gate_pay hSt hdS g₀) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dS k; letI := dA k
  exact port_vary_diagonal (xv k) _

lemma inflate_scalar (c : Hy K) : Op.inflate x (Op.scalar (G := G) c) = Op.scalar c := by
  obtain ⟨j0, α0, β0, _, dS0, _, dA0, xv0, _, hS0, hA0, _, hdS0, _, hdA0, hX0, _⟩ :=
    inflate_repr x (0 : Op A K G)
  obtain ⟨jc, cv, hc⟩ := g_surj K (germEquiv K c)
  let j := j0.joint jc
  let r0 := Reidx.grow (Stage.le_joint_left j0 jc)
  let rc := Reidx.grow (Stage.le_joint_right j0 jc)
  have hSt : S.token = g j (fun k => α0 (r0 k)) := hS0.trans (g_reidx r0 α0).symm
  have hAt : A.token = g j (fun k => β0 (r0 k)) := hA0.trans (g_reidx r0 β0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j (fun k => dS0 (r0 k)) :=
    hdS0.trans (pay_reidx r0 dS0).symm
  have hdA : payload (inferInstance : HIdx A).idxDec = pay j (fun k => dA0 (r0 k)) :=
    hdA0.trans (pay_reidx r0 dA0).symm
  have hX : payload x = pay j (fun k => xv0 (r0 k)) := hX0.trans (pay_reidx r0 xv0).symm
  have hC : germEquiv K c = g j (fun k => cv (rc k)) := hc.symm.trans (g_reidx rc cv).symm
  refine op_eq_of_pay (OpExt.inflate_pay hSt hAt hX (OpExt.scalar_pay hAt hdA hC))
    (OpExt.scalar_pay hSt hdS hC) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dS0 (r0 k); letI := dA0 (r0 k)
  exact port_vary_diagonal (xv0 (r0 k)) _

lemma inflate_rat [NumberField K] [Nonempty S] (n : Hy ℕ) (M : Op A K G) :
    (Op.inflate x M).Rat n ↔ M.Rat n := by
  unfold Op.Rat
  simp_rw [← inflate_scalar x, ← inflate_mul, inflate_good]

lemma rawRank_inflate (M : Op A K G) :
    (Op.inflate x M).rawRank * hcard A = M.rawRank * hcard S := by
  obtain ⟨j, α, β, fS, _, fA, _, xv, mv, hSt, hAt, hfS, _, hfA, _, hX, hM⟩ := inflate_repr x M
  have hcA : hcard A = germ j (fun k => letI := fA k; Fintype.card (β k)) := by
    unfold hcard; rw [hAt]
    change germ j (fun k => Nat.card (β k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fA k; exact Nat.card_eq_fintype_card)
  have hcS : hcard S = germ j (fun k => letI := fS k; Fintype.card (α k)) := by
    unfold hcard; rw [hSt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fS k; exact Nat.card_eq_fintype_card)
  rw [OpExt.rawRank_eq_pay hSt hfS (OpExt.inflate_pay hSt hAt hX hM),
      OpExt.rawRank_eq_pay hAt hfA hM, hcA, hcS, germ_mul, germ_mul]
  refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
  letI := fS k; letI := fA k
  have hmap : ((xv k).infM (mv k)).map (fun a => a.coeff 1) =
      (xv k).infM ((mv k).map (fun a => a.coeff 1)) :=
    port_vary_map (xv k) (mv k) (fun a => a.coeff 1) (by simp)
  rw [hmap]
  simpa only [Nat.card_eq_fintype_card] using port_rank_infM (xv k) ((mv k).map (fun a => a.coeff 1))

end RingLaws

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
