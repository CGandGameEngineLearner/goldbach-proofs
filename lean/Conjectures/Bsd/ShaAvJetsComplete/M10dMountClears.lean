import Conjectures.Bsd.ShaAvJetsComplete.M10c2OpPortCoeff
import Conjectures.Bsd.ShaAvJetsComplete.M06FiniteApi

/-!
`OnPort`, `Clears`, `Plain`, `Low`, `Robust`, `HTag`, and `mount` helpers
for the `SF.Jets` workshop assembly on `Conjectures.Bsd.ShaAvArenaV2`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/{OnPort,Collect,Mount}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace JetsExt

/-! ## `OnPort` laws -/

section OnPort

variable {S A B : Obj.{0}} {K : Type} [Field K]
  {p : HP S A} {q : HP S B} {f g : Op S K Gate}

lemma onPort_larger [HIdx S] [HIdx A] [HIdx B] {q' : HP A B}
    (h : OnPort (hpSub p q') f) : OnPort p f := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨Op.inflate q' C, (OpAlg.inflate_subport p q' C).symm⟩

lemma onPort_commute [HIdx S] [HIdx A] [HIdx B] [Nonempty S]
    (hf : OnPort p f) (hp : f.Pure) (hg : OnPort q g) (ho : hpOrth p q) :
    Commute f g := by
  obtain ⟨C, rfl⟩ := hf
  obtain ⟨D, rfl⟩ := hg
  have hC : C.Pure := by
    obtain ⟨j, α, β, _, _, _, _, pv, cv, hSt, hAt, _, _, _, _, hP, hCp⟩ :=
      OpAlg.inflate_repr p C
    obtain ⟨s0⟩ := ‹Nonempty S›
    obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s0).trans hSt)
    have hinf_supp := (OpExt.supported_iff_pay {1} hSt (OpExt.inflate_pay hSt hAt hP hCp)).mp hp
    refine (OpExt.supported_iff_pay {1} hAt hCp).mpr ?_
    rw [← eventually_reidx_iff rs]
    refine ((eventually_reidx_iff rs _).mpr hinf_supp).mono fun k hk a b g₀ hne => ?_
    let s_a := (pv (rs k)).put (sv k) a
    let s_b := (pv (rs k)).put (sv k) b
    have hfib : (pv (rs k)).Fiber s_a s_b := by
      simp [Port.Fiber, s_a, s_b, (pv (rs k)).get_put, (pv (rs k)).put_put]
    have hval : (pv (rs k)).infM (cv (rs k)) s_a s_b = cv (rs k) a b := by
      simp [Port.infM, Port.vary, hfib, s_a, s_b, (pv (rs k)).get_put]
    exact hk s_a s_b g₀ (by rw [hval]; exact hne)
  exact OpAlg.pure_commute_inflate ho hC D

lemma onPort_mul [HIdx S] [HIdx A] (hf : OnPort p f) (hg : OnPort p g) :
    OnPort p (f * g) := by
  obtain ⟨C, rfl⟩ := hf; obtain ⟨D, rfl⟩ := hg
  exact ⟨C * D, OpAlg.inflate_mul p C D⟩

lemma onPort_one [HIdx S] [HIdx A] : OnPort p (1 : Op S K Gate) :=
  ⟨1, OpAlg.inflate_one p⟩

lemma onPort_gate [HIdx S] [HIdx A] (g₀ : Gate) :
    OnPort p (Op.gate g₀ : Op S K Gate) :=
  ⟨Op.gate g₀, OpAlg.inflate_gate p g₀⟩

end OnPort

/-! ## `Clears` laws -/

section Clears

variable {S : Obj.{0}} {K : Type} [Field K] [HIdx S] {n : Hy ℕ}
    {X Y : Op S K Gate} {a b : ℝ}

lemma clears_mono [NumberField K] (h : Clears n a X) (hle : a ≤ b) : Clears n b X := by
  obtain ⟨x, hx, c, d, e, f⟩ := h
  exact ⟨x, hx, c, d.trans hle, e, f.trans hle⟩

lemma clears_rat [NumberField K] (h : Clears n a X) : Op.Rat n X := by
  obtain ⟨x, hx, c, -, e, -⟩ := h
  exact ⟨x, hx, c, e⟩

lemma clears_free [NumberField K] (h : Op.Good n X) (hz : Op.cost n X = 0) :
    Clears n 0 X :=
  ⟨1, one_ne_zero, by
    dsimp only
    rw [OpAlg.scalar_one, one_mul]
    exact ⟨OpAlg.good_one, (OpAlg.cost_one n).le, h, hz.le⟩⟩

lemma clears_mul [NumberField K] [Fits S n] (h : Clears n a X) (h' : Clears n b Y) :
    Clears n (a + b) (X * Y) := by
  obtain ⟨x, hx, c, d, e, f⟩ := h
  obtain ⟨y, hy, i, j, k, l⟩ := h'
  refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
  dsimp only
  rw [OpAlg.scalar_mul, (OpAlg.scalar_commute y X).mul_mul_mul_comm]
  exact ⟨OpAlg.Good.mul c i, (OpAlg.Good.cost_mul_le c i).trans (add_le_add d j),
    OpAlg.Good.mul e k, (OpAlg.Good.cost_mul_le e k).trans (add_le_add f l)⟩

end Clears

/-! ## `Plain`, `Low`, and `Robust` laws -/

section PlainLowRobust

variable {S A : Obj.{0}} {K : Type} [Field K] [NumberField K] [HIdx S] {n : Hy ℕ}

lemma plain_one [HIdx A] (p : HP S A) : Plain n p (1 : Op S K Gate) :=
  ⟨onPort_one, OpAlg.pure_one, OpAlg.rat_one, isUnit_one⟩

lemma plain_mul [HIdx A] [Fits S n] {p : HP S A} {X Y : Op S K Gate}
    (hX : Plain n p X) (hY : Plain n p Y) : Plain n p (X * Y) :=
  ⟨onPort_mul hX.onPort hY.onPort, OpAlg.pure_mul hX.pure hY.pure,
    OpAlg.Rat.mul hX.rat hY.rat, hX.unit.mul hY.unit⟩

lemma low_mul_left [Fits S n] {ε : ℝ} {A X : Op S K Gate}
    (h : Low n ε X) (hA : Op.Rat n A) : Low n ε (A * X) := by
  obtain ⟨L, F, R, hl, hf, hr, hp, hk, rfl⟩ := h
  exact ⟨A * L, F, R, OpAlg.Rat.mul hA hl, hf, hr, hp, hk, by simp [mul_assoc]⟩

lemma low_mul_right [Fits S n] {ε : ℝ} {X B : Op S K Gate}
    (h : Low n ε X) (hB : Op.Rat n B) : Low n ε (X * B) := by
  obtain ⟨L, F, R, hl, hf, hr, hp, hk, rfl⟩ := h
  exact ⟨L, F, R * B, hl, hf, OpAlg.Rat.mul hr hB, hp, hk, by simp [mul_assoc]⟩

def Robust {q : Nat.Primes} (v : FinEmb K q) (X : Op S K Gate) : Prop :=
  IsUnit X ∧ At v X

lemma robust_mul {q : Nat.Primes} {v : FinEmb K q} {X Y : Op S K Gate}
    (h : Robust v X) (k : Robust v Y) : Robust v (X * Y) :=
  ⟨h.1.mul k.1, OpAlg.local_mul h.2.1 k.2.1, by
    rw [Ring.inverse_mul (.inl h.1)]
    exact OpAlg.local_mul k.2.2 h.2.2⟩

lemma robust_inverse {q : Nat.Primes} {v : FinEmb K q} {X : Op S K Gate}
    (h : Robust v X) : Robust v (Ring.inverse X) :=
  ⟨h.1.ringInverse, h.2.2, by rw [Ring.inverse_inverse h.1]; exact h.2.1⟩

lemma robust_gate {q : Nat.Primes} (v : FinEmb K q) (g₀ : Gate) :
    Robust v (Op.gate g₀ : Op S K Gate) := by
  obtain ⟨hu, hinv⟩ := OpAlg.gate_info (S := S) (K := K) g₀
  refine ⟨hu, ?_, ?_⟩
  · exact OpAlg.Good.local (OpAlg.good_gate (n := (0 : Hy ℕ)) g₀) v
  · rw [hinv]; exact OpAlg.Good.local (OpAlg.good_gate (n := (0 : Hy ℕ)) g₀⁻¹) v

end PlainLowRobust

/-! ## `mount` ring hom and basic laws -/

section Mount

variable {S A : Obj.{0}} {K : Type} [Field K] [HIdx S] [HIdx A]

def mount (p : HP S A) : HMatrix A A K →+* Op S K Gate :=
  (OpAlg.inflateHom p).comp (OpAlg.ofMatrixHom (S := A) (K := K) (G := Gate))

lemma mount_apply (p : HP S A) (X : HMatrix A A K) :
    mount p X = Op.inflate p (Op.ofMatrix X) := rfl

lemma mount_pure [Nonempty S] (p : HP S A) (X : HMatrix A A K) : (mount p X).Pure :=
  (OpAlg.inflate_pure p (Op.ofMatrix X)).mpr (OpAlg.pure_ofMatrix X)

lemma mount_on (p : HP S A) (X : HMatrix A A K) : OnPort p (mount p X) :=
  ⟨Op.ofMatrix X, rfl⟩

lemma mount_comm_gate [Nonempty S] (p : HP S A) (X : HMatrix A A K) (g₀ : Gate) :
    Commute (mount p X) (Op.gate g₀) :=
  OpAlg.pure_commute_gate (mount_pure p X) g₀

lemma mount_unit (p : HP S A) {X : HMatrix A A K} (h : IsUnit X) :
    IsUnit (mount p X) :=
  OpAlg.inflate_isUnit p (OpAlg.isUnit_ofMatrix_of_isUnit h)

end Mount

/-! ## `Tag.mono` and `HTag` clearing -/

lemma tag_mono {K : Amb} {ι : Type*} {B : Matrix ι ι K} {a b : ℝ}
    (h : Tag B a) (hle : a ≤ b) : Tag B b := by
  obtain ⟨f, x, y, z, t⟩ := h
  exact ⟨f, x, y, z.trans hle, t⟩

def HTag {K : Amb} {A : Obj.{0}} (M : HMatrix A A K) (x : Hy ℝ) : Prop :=
  ∃ (j : Stage) (α : Sample → Type) (mv : ∀ k, Matrix (α k) (α k) K) (xv : Sample → ℝ),
    A.token = GermKit.g j α ∧ payload M = pay j mv ∧ x = germ j xv ∧
    ∀ᶠ k in base j, Tag (mv k) (xv k)

end JetsExt

end Conjectures.Bsd.ShaAvJetsComplete
