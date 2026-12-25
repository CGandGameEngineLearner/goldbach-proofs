import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace

/-!
Verbatim non-tactic port of ShaAV.SF and ShaFiniteness.Jets layers:
  - OAI.NumberTheory.ShaAV.SF.Base (ParamV extensions: Γ, Box, IsEdgeV, tagV, horizV)
  - OAI.NumberTheory.ShaFiniteness.ActData (upDySpec, upDy, dyLen, Sized)
  - OAI.NumberTheory.ShaAV.SF.Layout & Dummy (LayoutV, safe, dummy, spare, dummyGate)
  - OAI.NumberTheory.ShaAV.SF.Jets.Arena (pCap/Index/dF/lvl/allowance/Grid, ArenaV, SwitchV)
  - OAI.NumberTheory.ShaAV.SF.ActData (ActDataV, pK/jScale/j)
  - OAI.NumberTheory.ShaAV.SF.Jets.ArchKit (PadV, CoordV, LocalizesV, formalTauV, TorGoodV, FormalGoodV, ArchKitV)
  - OAI.NumberTheory.ShaAV.SF.Arch.Test (HPadV, HCoordV, twistV, gatesV, torTest, formalTest)
  - OAI.NumberTheory.ShaAV.SF.Jets.Pool (jStdV, kStdV, RelayV, PoolStdV, PoolV, WorkshopV)
  - OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit (Involved, permV, tinyV, TriV, TotalV, OverflowV, SideV,
      StepV, CloseV, GaugeBridgeV, EndpointV, TranslateV, PBridgeV, SpecsV, MatrixKitV)
  - OAI.NumberTheory.ShaAV.SF.Switches (SwitchV.Realizes, ArenaV.Offsets, ArenaV.target, ArenaV.Prepared)
  - OAI.NumberTheory.ShaAV.SF.ArenaImpossible (ArenaV.HasKit, ArenaTheory)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open NSA NSA.GermKit Pas Growth Filter ShelfModel

/-! ## ParamV Extensions (ShaAV.SF.Base, ShaAV.SF.Jets.Arena) -/

abbrev pΓ (u : ParamV) := Fin (2 * u.dim) → ZMod u.D
abbrev pBox (u : ParamV) := Fin u.d → Fin u.W
abbrev pGrid (u : ParamV) := GridV u.dim

def pCap (u : ParamV) : ℕ := (Param.pow2Aux ((100 * Param.A) * u.big.t)).val
abbrev pIndex (u : ParamV) : Type := Option (Fin (pCap u))
def pdF (u : ParamV) : ℕ := u.r ^ 5

def pLvl (u : ParamV) : pIndex u → ℕ
  | none => pdF u
  | some _ => u.D

def pAllowance (u : ParamV) : pIndex u → ℝ
  | none => u.X ^ 22
  | some _ => 1 / u.P ^ 100000000

def pStride (u : ParamV) : ℕ := 100 * (1 + u.dim) * Param.B

lemma pdF_dvd (u : ParamV) : pdF u ∣ u.D := by
  change u.r ^ 5 ∣ 2 ^ (100 * Param.B * (u.t * (1 + u.dim)))
  have hr : u.r = 2 ^ u.t := rfl
  rw [hr, ← pow_mul]
  apply pow_dvd_pow
  have : 5 ≤ 100 * Param.B * (1 + u.dim) := by
    change 5 ≤ 100 * 200000000 * (1 + u.dim)
    omega
  calc u.t * 5 ≤ u.t * (100 * Param.B * (1 + u.dim)) := Nat.mul_le_mul_left _ this
    _ = 100 * Param.B * (u.t * (1 + u.dim)) := by ring

lemma pLvl_dvd (u : ParamV) (i : pIndex u) : pLvl u i ∣ u.D := by
  cases i
  · exact pdF_dvd u
  · exact dvd_rfl

instance (u : ParamV) : NeZero u.D := by
  change NeZero (2 ^ (100 * Param.B * (u.t * (1 + u.dim))))
  exact ⟨pow_ne_zero _ (by decide)⟩

instance (u : ParamV) : NeZero (pdF u) := by
  change NeZero ((2 ^ u.t) ^ 5)
  exact ⟨pow_ne_zero _ (pow_ne_zero _ (by decide))⟩

instance (u : ParamV) (i : pIndex u) : NeZero (pLvl u i) := by
  cases i <;> unfold pLvl <;> infer_instance

def IsEdgeV {u : ParamV} (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tagV {u : ParamV} (q : Fin u.d → pΓ u) (e : Fin u.d → ℤ) (x : pBox u) (z : pΓ u) (b : Fin u.r) : pΓ u :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horizV {u : ParamV} (q : Fin u.d → pΓ u) (x : pBox u) : pΓ u :=
  ∑ i, (x i : ℤ) • q i

/-! ## Dyadic Scaling (ShaFiniteness.ActData — transparent def, identical value) -/

def upDySpec (x : ℝ) :
    { k : ℕ // (∃ l : ℕ, k = 2 ^ l) ∧ x ≤ k ∧ k ≤ 2 * max 1 x } := by
  apply Classical.choice
  obtain ⟨l, _, h₂⟩ := exists_nat_pow_near (le_max_left 1 x) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 ^ (l + 1), ⟨_, rfl⟩, ?_, ?_⟩
  · push_cast
    exact (le_max_right ..).trans h₂.le
  · push_cast
    rw [pow_succ']
    gcongr

def upDy (x : ℝ) : ℕ := (upDySpec x).val

def dyLen (n : Hy ℕ) (x : ℝ) : Hy ℕ := hyMap (fun m : ℕ => upDy (m * x)) n

def pK (u : ParamV) (n : Hy ℕ) (s : ℝ) : Hy ℕ := dyLen n (s * u.L ^ 2)

def pJScale (u : ParamV) (s : ℝ) : pIndex u → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ Param.C / (u.D : ℝ) ^ 2

def pJ (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u) : Hy ℕ := dyLen n (pJScale u s i)

/-! ## Payload Layout and Dummy Register (ShaAV.SF.Layout, Dummy) -/

structure LayoutV (u : ParamV) (M : Type) where
  y : Reg (pΓ u)
  mark : Reg M
  disj : Disjoint y.bits mark.bits

namespace LayoutV
variable {u : ParamV} {M : Type} (l : LayoutV u M)

def bits : Finset ℕ := l.y.bits ∪ l.mark.bits

def shift (f : M → pΓ u) : Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun := fun p => (p.1 - f p.2, p.2)
    invFun := fun p => (p.1 + f p.2, p.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  }

def perm : Equiv.Perm (pΓ u) →* Gate := l.y.gate

def safe : Subgroup Gate where
  carrier := {g | ∀ x, l.mark (g x) = l.mark x}
  one_mem' := fun _ => rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by
    rw [← hg (g⁻¹ x), ← Gate.mul_apply, mul_inv_cancel]
    rfl

lemma y_card_dyadic : Nat.card (pΓ u) = 2 ^ l.y.bits.card := l.y.card_eq

def dummy : Reg (pΓ u) := (Reg.exists_disjoint l.y.card_eq l.bits).choose

lemma dummy_disjoint : Disjoint l.dummy.bits l.bits :=
  (Reg.exists_disjoint l.y.card_eq l.bits).choose_spec

lemma dummy_disjoint_y : Disjoint l.dummy.bits l.y.bits :=
  l.dummy_disjoint.mono_right Finset.subset_union_left

def dummyGate : Gate :=
  (l.dummy.prod l.y l.dummy_disjoint_y).gate (Equiv.prodComm _ _)

end LayoutV

/-! ## ArenaV and SwitchV (ShaAV.SF.Jets.Arena) -/

structure ArenaV (u : ParamV) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  iso : pΓ u ≃+ pGrid u u.D
  lens : Arch K → Xtor u.dim ≃+ Xtor u.dim
  active : Finset Gal(K/ℚ)
  active_many : (Nat.card Gal(K/ℚ) : ℝ) ≤ u.Y * (active.card : ℝ)
  active_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → (σ ∈ active ↔ τ ∈ active)
  action : Gal(K/ℚ) → (pΓ u ≃+ pΓ u)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ
  Zone : Type
  zero : Zero Zone
  valid : (pIndex u → Gal(K/ℚ) → Zone) → Prop
  hit : FinEmb K p → Gal(K/ℚ) → (pIndex u → Zone) → (pIndex u → pΓ u) → Prop

namespace ArenaV
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K] (B : ArenaV u K)

def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta
def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬ Unram K q

open Classical in
def Light (z : pIndex u → Gal(K/ℚ) → B.Zone) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * (Finset.univ.sum fun w : FinEmb K q =>
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1 : ℝ) else 0) /
          (Nat.card (FinEmb K q) : ℝ))
      ≤ u.P ^ Param.A

end ArenaV

structure SwitchV {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) (M : Type) where
  β : pIndex u → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : pIndex u → Gal(K/ℚ) → B.Zone
  z_off : ∀ i, ∀ σ ∉ B.active, z i σ = B.zero.zero
  valid : B.valid z
  light : B.Light z

namespace SwitchV
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable {B : ArenaV u K} {M : Type} (S : SwitchV B M)

def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : pIndex u → pΓ u) : Prop :=
  B.hit w σ (fun i => S.z i σ) t

def CanShift {T : Type*} (w : FinEmb K B.p) (σ : Gal(K/ℚ))
    (tag : M → T) (sh : M → pΓ u) : Prop :=
  σ ∈ B.active → ∃ t, S.Hit w σ t ∧ ∃ χ : T → pΓ u, ∀ m,
    sh m = B.action σ (-(∑ i, S.β i m • t i)) + χ (tag m)

def Involved {q : Nat.Primes} (w : FinEmb K q) : Prop :=
  ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ S.z i σ ≠ S.z i τ

structure Realizes {T : Type*} (ev : Finset (FinEmb K B.p))
    (sh : FinEmb K B.p → M → pΓ u) (a : VPlace K B.p → M → T) : Prop where
  mass : (Nat.card (FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)
  branches (w) : w ∈ ev → ∃ A : Finset Gal(K/ℚ),
    (1 - 1 / u.X) * (Nat.card Gal(K/ℚ) : ℝ) ≤ A.card ∧
    ∀ σ ∈ A, S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)

end SwitchV

/-! ## ActDataV, ArchKitV, PoolV, WorkshopV -/

structure ActDataV (u : ParamV) extends Spectator where
  K : Amb
  nf : NumberField K
  gal : IsGalois ℚ K
  arena : @ArenaV u K nf gal

abbrev ActDataV.script {u : ParamV} (a : ActDataV u) : Script where
  K := a.K
  field := inferInstance
  numberField := a.nf
  galois := a.gal
  S := a.S
  n := a.n
  idx := a.idx
  ne := a.ne
  fits := a.fits

namespace Jets

abbrev PadV (dim j : ℕ) := Fin (j ^ (dim + 1)) × Fin j
abbrev CoordV (u : ParamV) (d j : ℕ) := pGrid u d × PadV u.dim j

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
def LocalizesV (B : ArenaV u K) {d : ℕ} {ι : Type} [Fintype ι]
    (point : ι → pGrid u d) (t : Xtor u.dim)
    (ε τ R : ℝ) (M : Matrix ι ι K) : Prop :=
  ∀ e : Arch K,
    ∃ src dst : pGrid u d → pGrid u u.D,
      (t = 0 → src = dst) ∧
      (∀ g : pGrid u d, dist (B.lens e g.val) (src g : Xtor u.dim) ≤ R) ∧
      (∀ g : pGrid u d, dist (B.lens e (g.val + t)) (dst g : Xtor u.dim) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
        ∀ x y,
          ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤ Real.exp (-τ)

def formalTauV (u : ParamV) (j : ℕ) : ℝ :=
  j * (u.D : ℝ) ^ 2 * u.L ^ 3000 / u.P ^ Param.C

structure TorGoodV (B : ArenaV u K) (d j : ℕ) [NeZero d]
    (t : pΓ u) (M : Matrix (CoordV u d j) (CoordV u d j) K) : Prop where
  rank : M.rank = Fintype.card (CoordV u d j)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (j * u.L ^ 1000)
  loc :
    LocalizesV B Prod.fst (B.iso t) (1 / u.L ^ 30) (j * u.L ^ 3500) (u.L ^ 2000 / d) M

structure FormalGoodV (B : ArenaV u K) (d j k : ℕ) [NeZero d]
    (M : Matrix (CoordV u d j × Fin k) (CoordV u d j × Fin k) K) : Prop where
  rank : M.rank = Fintype.card (CoordV u d j × Fin k)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (((j : ℝ) + y.2.val - x.2.val) * u.L ^ 2)
  tri : ∀ x y : CoordV u d j × Fin k, y.2 < x.2 → M x y = 0
  loc : (k : ℝ) ≤ formalTauV u j →
    LocalizesV B (fun x => x.1.1) 0
      (1 / u.P ^ (160 * Param.A)) (formalTauV u j) (1 / u.P ^ (2000 * Param.A)) M

structure ArchKitV (B : ArenaV u K) where
  tor (d j : ℕ) (t : pΓ u) : Matrix (CoordV u d j) (CoordV u d j) K
  formal (d j k : ℕ) (axis : Fin u.dim) :
    Matrix (CoordV u d j × Fin k) (CoordV u d j × Fin k) K
  tor_good : ∀ d [NeZero d], d ∣ u.D → d < u.D → ∀ᶠ j in atTop, (∃ n : ℕ, j = 2 ^ n) →
    ∀ t, TorGoodV B d j t (tor d j t)
  formal_good : ∀ᶠ j in atTop, (∃ n : ℕ, j = 2 ^ n) →
    ∀ k axis, FormalGoodV B u.D j k (formal u.D j k axis)

/-! ## Hyperfinite Test Operators (ShaAV.SF.Arch.Test, Pool) -/

def HPadV (dim : ℕ) (j : Hy ℕ) : Obj.{0} := ProdObj (HFin (hyMap (fun m => m ^ (dim + 1)) j)) (HFin j)
def HCoordV (u : ParamV) (d : ℕ) (j : Hy ℕ) : Obj.{0} := ProdObj (fixed (pGrid u d)) (HPadV u.dim j)

def jStdV (u : ParamV) (n : ℕ) (s : ℝ) (i : pIndex u) : ℕ := upDy (n * pJScale u s i)
def kStdV (u : ParamV) (n : ℕ) (s : ℝ) : ℕ := upDy (n * (s * u.L ^ 2))
abbrev RelayV (u : ParamV) (n : ℕ) (s : ℝ) (i : pIndex u) := CoordV u (pLvl u i) (jStdV u n s i)
abbrev PoolStdV (u : ParamV) (n : ℕ) (s : ℝ) := ∀ i : pIndex u, RelayV u n s i
abbrev StationV (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u) := HCoordV u (pLvl u i) (pJ u n s i)
abbrev ProbeV (u : ParamV) (n : Hy ℕ) (s : ℝ) := HFin (pK u n s)

def PoolV (u : ParamV) (n : Hy ℕ) (s : ℝ) : Obj.{0} :=
  Obj.ofToken (G.map (fun m : ℕ => PoolStdV u m s) (germEquiv ℕ n))

private theorem germEquiv_hyMap_g {α β : Type} (f : α → β) {n : Hy α} {s : Stage} {nv : Sample → α}
    (hn : NSA.GermKit.g s nv = germEquiv α n) :
    germEquiv β (hyMap f n) = NSA.GermKit.g s (fun k => f (nv k)) := by
  rw [hyMap, ← hn, G.map_g, Equiv.apply_symm_apply]

private theorem fixed_tok_g (α : Type) (s : Stage) :
    (fixed α).token = NSA.GermKit.g s (fun _ => α) := by
  change gc Type α = g s (fun _ => α)
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

private lemma d_mk_eq_of_heq {A₁ A₂ : Type} {v₁ : A₁} {v₂ : A₂}
    (hA : A₁ = A₂) (hv : HEq v₁ v₂) :
    (⟨A₁, v₁⟩ : NSA.GermKit.D.{0}) = ⟨A₂, v₂⟩ := by
  subst hA; cases eq_of_heq hv; rfl

def PoolV.port (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u) :
    HP (PoolV u n s) (StationV u n s i) := by
  classical
  let sn := g_surj ℕ (germEquiv ℕ n)
  let sj := sn.choose
  let nv := sn.choose_spec.choose
  have hn : NSA.GermKit.g sj nv = germEquiv ℕ n := sn.choose_spec.choose_spec
  have hP : (HP (PoolV u n s) (StationV u n s i)).token =
      NSA.GermKit.g sj (fun m => Port (PoolStdV u (nv m) s) (RelayV u (nv m) s i)) := by
    rw [HP, obj₂, Obj.token_ofToken, PoolV, Obj.token_ofToken, StationV, HCoordV, HPadV,
      ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, HFin, HFin,
      Obj.token_ofToken, Obj.token_ofToken, ← hn, fixed_tok_g (pGrid u (pLvl u i)) sj]
    have h1 := germEquiv_hyMap_g (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) hn
    have h2 := germEquiv_hyMap_g (fun m : ℕ => m ^ (u.dim + 1)) h1.symm
    change G.map₂ (fun α β => Port α β) _ (G.map₂ Prod _ (G.map₂ Prod
      (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim + 1)) (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) n))))
      (G.map Fin (germEquiv ℕ (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) n))))) = _
    rw [h2, h1]; rfl
  exact fromPayload _ (pay sj (fun m => Port.coord (RelayV u (nv m) s) i)) ((tok_pay ..).trans hP.symm)

/-- Helper: HIdx for HFin, fixed, ProdObj, and PoolV. -/
def hidxHFin (m : Hy ℕ) : HIdx (HFin m) := by
  classical
  let sn := g_surj ℕ (germEquiv ℕ m)
  let s := sn.choose; let mv := sn.choose_spec.choose
  have hF : (FintObj (HFin m)).token = NSA.GermKit.g s (fun k => Fintype (Fin (mv k))) := by
    rw [FintObj, obj₁, Obj.token_ofToken, HFin, Obj.token_ofToken, ← sn.choose_spec.choose_spec]; rfl
  have hD : (DecEqObj (HFin m)).token = NSA.GermKit.g s (fun k => DecidableEq (Fin (mv k))) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, HFin, Obj.token_ofToken, ← sn.choose_spec.choose_spec]; rfl
  exact ⟨fromPayload _ (pay s (fun k => (inferInstance : Fintype (Fin (mv k))))) ((tok_pay ..).trans hF.symm),
    fromPayload _ (pay s (fun k => (inferInstance : DecidableEq (Fin (mv k))))) ((tok_pay ..).trans hD.symm)⟩

def hidxFixed (α : Type) [Fintype α] [DecidableEq α] : HIdx (fixed α) := by
  have hF : (FintObj (fixed α)).token = NSA.GermKit.g Stage.first (fun _ => Fintype α) := by
    rw [FintObj, obj₁, Obj.token_ofToken]; rfl
  have hD : (DecEqObj (fixed α)).token = NSA.GermKit.g Stage.first (fun _ => DecidableEq α) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken]; rfl
  exact ⟨fromPayload _ (pay Stage.first (fun _ => (inferInstance : Fintype α))) ((tok_pay ..).trans hF.symm),
    fromPayload _ (pay Stage.first (fun _ => (inferInstance : DecidableEq α))) ((tok_pay ..).trans hD.symm)⟩

def hidxProd {A B : Obj.{0}} (hA : HIdx A) (hB : HIdx B) : HIdx (ProdObj A B) := by
  classical
  let s := (support A.token).joint ((support B.token).joint
    ((support (payload hA.idxFin)).joint ((support (payload hA.idxDec)).joint
      ((support (payload hB.idxFin)).joint (support (payload hB.idxDec))))))
  let pα := support_le (d := A.token) (j := s) (Stage.le_joint_left ..)
  let pβ := support_le (d := B.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let pfa := support_le (d := payload hA.idxFin) (j := s)
    ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
  let pda := support_le (d := payload hA.idxDec) (j := s)
    ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))
  let pfb := support_le (d := payload hB.idxFin) (j := s)
    ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))))
  let pdb := support_le (d := payload hB.idxDec) (j := s)
    ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))))
  let α := pα.choose; have hα := pα.choose_spec
  let β := pβ.choose; have hβ := pβ.choose_spec
  let fa := pfa.choose; have hfa := pfa.choose_spec
  let da := pda.choose; have hda := pda.choose_spec
  let fb := pfb.choose; have hfb := pfb.choose_spec
  let db := pdb.choose; have hdb := pdb.choose_spec
  have hF : (FintObj (ProdObj A B)).token = NSA.GermKit.g s (fun k => Fintype (α k × β k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, ProdObj, obj₂, Obj.token_ofToken, ← hα, ← hβ]; rfl
  have hD : (DecEqObj (ProdObj A B)).token = NSA.GermKit.g s (fun k => DecidableEq (α k × β k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, ProdObj, obj₂, Obj.token_ofToken, ← hα, ← hβ]; rfl
  have hFa' : ∀ᶠ k in base s, (fa k).type = Fintype (α k) := by
    have := (tok_payload hA.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hfa] at this; exact geq.mp this
  have hFb' : ∀ᶠ k in base s, (fb k).type = Fintype (β k) := by
    have := (tok_payload hB.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hβ])
    rw [← hfb] at this; exact geq.mp this
  have hDa' : ∀ᶠ k in base s, (da k).type = DecidableEq (α k) := by
    have := (tok_payload hA.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hda] at this; exact geq.mp this
  have hDb' : ∀ᶠ k in base s, (db k).type = DecidableEq (β k) := by
    have := (tok_payload hB.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hβ])
    rw [← hdb] at this; exact geq.mp this
  let prf := reindex_of_eventually (hFa'.and hFb')
  let prd := reindex_of_eventually (hDa'.and hDb')
  let rf := prf.choose; have hrf := prf.choose_spec.2
  let rd := prd.choose; have hrd := prd.choose_spec.2
  let fp : ∀ k, Fintype (α (rf k) × β (rf k)) := fun k =>
    letI := cast (hrf k).1 (fa (rf k)).val
    letI := cast (hrf k).2 (fb (rf k)).val
    inferInstance
  let dp : ∀ k, DecidableEq (α (rd k) × β (rd k)) := fun k =>
    letI := cast (hrd k).1 (da (rd k)).val
    letI := cast (hrd k).2 (db (rd k)).val
    inferInstance
  exact ⟨fromPayload _ (pay rf.stage fp) ((tok_pay ..).trans (by
      change NSA.GermKit.g rf.stage (fun k => Fintype (α (rf k) × β (rf k))) = _
      rw [g_reidx rf (fun k => Fintype (α k × β k)), hF])),
    fromPayload _ (pay rd.stage dp) ((tok_pay ..).trans (by
      change NSA.GermKit.g rd.stage (fun k => DecidableEq (α (rd k) × β (rd k))) = _
      rw [g_reidx rd (fun k => DecidableEq (α k × β k)), hD]))⟩

def hidxStation (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u) : HIdx (StationV u n s i) :=
  hidxProd (hidxFixed (pGrid u (pLvl u i)))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u n s i))) (hidxHFin (pJ u n s i)))

def hidxProbe (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (ProbeV u n s) :=
  hidxHFin (pK u n s)

def hidxBoth (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u) :
    HIdx (ProdObj (StationV u n s i) (ProbeV u n s)) :=
  hidxProd (hidxStation u n s i) (hidxProbe u n s)

/-- Internal twist, gates, and test operators (ShaAV.SF.Arch.Test). -/
def twistV (u : ParamV) (d : ℕ) [NeZero d] (j : Hy ℕ) (fn : pGrid u d → Gate) :
    Op (HCoordV u d j) K Gate := by
  classical
  letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
  let sj := g_surj ℕ (germEquiv ℕ j)
  let s := sj.choose; let jv := sj.choose_spec.choose
  have hj : NSA.GermKit.g s jv = germEquiv ℕ j := sj.choose_spec.choose_spec
  have hA : (Arr (HCoordV u d j) (fixed Gate)).token =
      NSA.GermKit.g s (fun k => CoordV u d (jv k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂,
      Obj.token_ofToken, Obj.token_ofToken, HFin, HFin, Obj.token_ofToken, Obj.token_ofToken,
      germEquiv_hyMap_g (fun m => m ^ (u.dim + 1)) hj, ← hj, fixed_tok_g (pGrid u d) s, fixed_tok_g Gate s]
    rfl
  exact Op.control (fromPayload _ (pay s (fun _ c => fn c.1)) ((tok_pay ..).trans hA.symm))

def gatesV (B : ArenaV u K) {M : Type} (l : LayoutV u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : pGrid u d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (GridV.inc hd q))

def ArchKitV.torOp {B : ArenaV u K} (J : ArchKitV B) (d : ℕ) (j : Hy ℕ) (t : pΓ u) :
    Op (HCoordV u d j) K Gate := by
  classical
  let sj := g_surj ℕ (germEquiv ℕ j)
  let s := sj.choose; let jv := sj.choose_spec.choose
  have hj : NSA.GermKit.g s jv = germEquiv ℕ j := sj.choose_spec.choose_spec
  have hM : (HMatrix (HCoordV u d j) (HCoordV u d j) K).token =
      NSA.GermKit.g s (fun k => Matrix (CoordV u d (jv k)) (CoordV u d (jv k)) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂,
      Obj.token_ofToken, Obj.token_ofToken, HFin, HFin, Obj.token_ofToken, Obj.token_ofToken,
      germEquiv_hyMap_g (fun m => m ^ (u.dim + 1)) hj, ← hj, fixed_tok_g (pGrid u d) s]
    rfl
  exact Op.ofMatrix (fromPayload _ (pay s (fun k => J.tor d (jv k) t)) ((tok_pay ..).trans hM.symm))

def ArchKitV.formalOp {B : ArenaV u K} (J : ArchKitV B) (d : ℕ) (j k : Hy ℕ) (axis : Fin u.dim) :
    Op (ProdObj (HCoordV u d j) (HFin k)) K Gate := by
  classical
  let s := (support (germEquiv ℕ j)).joint (support (germEquiv ℕ k))
  let pj := support_le (d := germEquiv ℕ j) (j := s) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ k) (j := s) (Stage.le_joint_right ..)
  let jv := pj.choose; have hj := pj.choose_spec
  let kv := pk.choose; have hk := pk.choose_spec
  have hM : (HMatrix (ProdObj (HCoordV u d j) (HFin k)) (ProdObj (HCoordV u d j) (HFin k)) K).token =
      NSA.GermKit.g s (fun r => Matrix (CoordV u d (jv r) × Fin (kv r)) (CoordV u d (jv r) × Fin (kv r)) K) := by
    have hpow := germEquiv_hyMap_g (fun m => m ^ (u.dim + 1)) hj
    rw [HMatrix, obj₂, Obj.token_ofToken, ProdObj, obj₂, Obj.token_ofToken,
      HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
      HFin, HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, Obj.token_ofToken,
      hpow, fixed_tok_g (pGrid u d) s,
      congrArg (G.map Fin) hj.symm, congrArg (G.map Fin) hk.symm]
    rfl
  exact Op.ofMatrix (fromPayload _ (pay s (fun r => J.formal d (jv r) (kv r) axis)) ((tok_pay ..).trans hM.symm))

def ArchKitV.torTest {B : ArenaV u K} (J : ArchKitV B) (d : ℕ) [NeZero d]
    (j : Hy ℕ) (t : pΓ u) (fn : pGrid u d → Gate) : Op (HCoordV u d j) K Gate :=
  letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
  twistV u d j fn⁻¹ * J.torOp d j t * twistV u d j fn

def ArchKitV.formalTest {B : ArenaV u K} (J : ArchKitV B) (d : ℕ) [NeZero d]
    (j k : Hy ℕ) (axis : Fin u.dim) (fn : pGrid u d → Gate) :
    Op (ProdObj (HCoordV u d j) (HFin k)) K Gate :=
  letI : HIdx (ProdObj (HCoordV u d j) (HFin k)) :=
    hidxProd (hidxProd (hidxFixed (pGrid u d))
      (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))) (hidxHFin k)
  Op.inflate hpFst (twistV u d j fn⁻¹) * J.formalOp d j k axis * Op.inflate hpFst (twistV u d j fn)

structure WorkshopV (D : ActDataV u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (ProdObj (PoolV u D.n s) (ProbeV u D.n s))

namespace WorkshopV
variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def pool : HP D.S (PoolV u D.n s) := hpSub W.port hpFst
def probe : HP D.S (ProbeV u D.n s) := hpSub W.port hpSnd
def station (i : pIndex u) : HP D.S (StationV u D.n s i) := hpSub W.pool (PoolV.port u D.n s i)
def fl : HP D.S (HFin (pJ u D.n s none)) := hpSub (W.station none) (hpSub hpSnd hpSnd)

private lemma payload_fromPayload {I : Obj.{0}} (d : NSA.GermKit.G NSA.GermKit.D.{0})
    (h : tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private lemma d_eq_heq {A₁ A₂ : Type} {v₁ : A₁} {v₂ : A₂}
    (h : (⟨A₁, v₁⟩ : NSA.GermKit.D.{0}) = ⟨A₂, v₂⟩) : A₁ = A₂ ∧ HEq v₁ v₂ := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma port_fst_heq {A₁ A₂ B₁ B₂ : Type} (eA : A₁ = A₂) (eB : B₁ = B₂) :
    HEq (Port.fst : Port (A₁ × B₁) A₁) (Port.fst : Port (A₂ × B₂) A₂) := by
  subst eA; subst eB; exact HEq.rfl

private lemma port_snd_heq {A₁ A₂ B₁ B₂ : Type} (eA : A₁ = A₂) (eB : B₁ = B₂) :
    HEq (Port.snd : Port (A₁ × B₁) B₁) (Port.snd : Port (A₂ × B₂) B₂) := by
  subst eA; subst eB; exact HEq.rfl

private lemma port_orth_of_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
    {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port S₁ B₁} {y₂ : Port S₂ B₂}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂)
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (h : x₂.Orth y₂) : x₁.Orth y₁ := by
  subst eS; subst eA; subst eB
  cases eq_of_heq hx; cases eq_of_heq hy
  exact h

private lemma port_sub_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
    {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port A₁ B₁} {y₂ : Port A₂ B₂}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂)
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) : HEq (x₁.sub y₁) (x₂.sub y₂) := by
  subst eS; subst eA; subst eB
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

private theorem hpSub_pay_compat {S A B : Obj.{0}} (x : HP S A) (y : HP A B)
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = NSA.GermKit.g s α) (hA : A.token = NSA.GermKit.g s β)
    (hB : B.token = NSA.GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (β k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv) :
    ∃ (r : Reidx s) (zv : ∀ k, Port (α (r k)) (γ (r k))),
      payload (hpSub x y) = pay r.stage zv ∧
      ∀ᶠ k in base r.stage, zv k = (xv (r k)).sub (yv (r k)) := by
  classical
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
  let β0 := (support_le (d := A.token) (j := s0) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ0 := (support_le (d := B.token) (j := s0) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS0 : NSA.GermKit.g s0 α0 = S.token := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec
  have hA0 : NSA.GermKit.g s0 β0 = A.token := (support_le (d := A.token) (j := s0) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB0 : NSA.GermKit.g s0 γ0 = B.token := (support_le (d := B.token) (j := s0) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx0 : (HP S A).token = NSA.GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPy0 : (HP A B).token = NSA.GermKit.g s0 (fun k => Port (β0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hA0, ← hB0]; rfl
  let px := exists_pay ((tok_payload x).trans hPx0)
  let rx := px.choose; let xv0 := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
  let ry := py.choose; let yv0 := py.choose_spec.choose
  let w := s.joint ry.stage
  let q1 : Reidx s := Reidx.grow (Stage.le_joint_left s ry.stage)
  let q0 : Reidx ry.stage := Reidx.grow (Stage.le_joint_right s ry.stage)
  have hS_eq : (fun k => α0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => α (q1 k)) := by
    apply geq.mp
    change NSA.GermKit.g q0.stage _ = NSA.GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => α0 (rx (ry k))), g_reidx ry (fun k => α0 (rx k)), g_reidx rx α0, hS0, hS,
      g_reidx q1 α]
  have hA_eq : (fun k => β0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => β (q1 k)) := by
    apply geq.mp
    change NSA.GermKit.g q0.stage _ = NSA.GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => β0 (rx (ry k))), g_reidx ry (fun k => β0 (rx k)), g_reidx rx β0, hA0, hA,
      g_reidx q1 β]
  have hB_eq : (fun k => γ0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => γ (q1 k)) := by
    apply geq.mp
    change NSA.GermKit.g q0.stage _ = NSA.GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => γ0 (rx (ry k))), g_reidx ry (fun k => γ0 (rx k)), g_reidx rx γ0, hB0, hB,
      g_reidx q1 γ]
  have hx_eq : (fun k => (⟨Port (α0 (rx (ry (q0 k)))) (β0 (rx (ry (q0 k)))), xv0 (ry (q0 k))⟩ : NSA.GermKit.D.{0}))
      =ᶠ[base w] (fun k => ⟨Port (α (q1 k)) (β (q1 k)), xv (q1 k)⟩) := by
    apply geq.mp
    have e1 := px.choose_spec.choose_spec.trans hx
    rw [← pay_reidx ry xv0, ← pay_reidx q0 (fun k => xv0 (ry k)), ← pay_reidx q1 xv] at e1
    exact e1
  have hy_eq : (fun k => (⟨Port (β0 (rx (ry (q0 k)))) (γ0 (rx (ry (q0 k)))), yv0 (q0 k)⟩ : NSA.GermKit.D.{0}))
      =ᶠ[base w] (fun k => ⟨Port (β (q1 k)) (γ (q1 k)), yv (q1 k)⟩) := by
    apply geq.mp
    have e2 := py.choose_spec.choose_spec.trans hy
    rw [← pay_reidx q0 yv0, ← pay_reidx q1 yv] at e2
    exact e2
  have hpay_eq : payload (hpSub x y) =
      pay w (fun k => (xv (q1 k)).sub (yv (q1 k))) := by
    have hraw : payload (hpSub x y) = pay ry.stage (fun k => (xv0 (ry k)).sub (yv0 k)) := by
      unfold hpSub
      exact payload_fromPayload _ _
    rw [hraw, ← pay_reidx q0 (fun k => (xv0 (ry k)).sub (yv0 k))]
    change pay w (fun k => (xv0 (ry (q0 k))).sub (yv0 (q0 k))) = pay w _
    apply geq.mpr
    refine (hS_eq.and (hA_eq.and (hB_eq.and (hx_eq.and hy_eq)))).mono fun k ⟨eS, eA, eB, ex, ey⟩ => ?_
    dsimp only at eS eA eB ex ey
    have hheq := port_sub_heq eS eA eB (d_eq_heq ex).2 (d_eq_heq ey).2
    exact d_mk_eq_of_heq (congrArg₂ Port eS eB) hheq
  exact ⟨q1, fun k => (xv (q1 k)).sub (yv (q1 k)), hpay_eq, Eventually.of_forall fun _ => rfl⟩

lemma orth_probe (i : pIndex u) : hpOrth (W.station i) W.probe := by
  classical
  let sn := g_surj ℕ (germEquiv ℕ D.n)
  let s0 := sn.choose; let nv := sn.choose_spec.choose
  have hn : NSA.GermKit.g s0 nv = germEquiv ℕ D.n := sn.choose_spec.choose_spec
  let α_pool : Sample → Type := fun k => PoolStdV u (nv k) s
  let β_probe : Sample → Type := fun k => Fin (kStdV u (nv k) s)
  let γ_st : Sample → Type := fun k => RelayV u (nv k) s i
  have hPool : (PoolV u D.n s).token = NSA.GermKit.g s0 α_pool := by
    rw [PoolV, Obj.token_ofToken, ← hn]; rfl
  have hProbe : (ProbeV u D.n s).token = NSA.GermKit.g s0 β_probe := by
    rw [ProbeV, HFin, Obj.token_ofToken]
    have h1 := germEquiv_hyMap_g (fun m : ℕ => upDy ((m : ℝ) * (s * u.L ^ 2))) hn
    change G.map Fin (germEquiv ℕ (hyMap (fun m : ℕ => upDy ((m : ℝ) * (s * u.L ^ 2))) D.n)) = _
    rw [h1]; rfl
  have hSt : (StationV u D.n s i).token = NSA.GermKit.g s0 γ_st := by
    rw [StationV, HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
      HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, fixed_tok_g (pGrid u (pLvl u i)) s0]
    have h1 := germEquiv_hyMap_g (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) hn
    have h2 := germEquiv_hyMap_g (fun m : ℕ => m ^ (u.dim + 1)) h1.symm
    change G.map₂ Prod _ (G.map₂ Prod
      (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim + 1)) (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) D.n))))
      (G.map Fin (germEquiv ℕ (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s i)) D.n)))) = _
    rw [h2, h1]; rfl
  have hProd : (ProdObj (PoolV u D.n s) (ProbeV u D.n s)).token =
      NSA.GermKit.g s0 (fun k => α_pool k × β_probe k) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hPool, hProbe]; rfl
  let s1 := s0.joint (support D.S.token)
  let q0 : Reidx s0 := Reidx.grow (Stage.le_joint_left s0 (support D.S.token))
  obtain ⟨αS, hS⟩ := support_le (d := D.S.token) (j := s1) (Stage.le_joint_right s0 (support D.S.token))
  have hProd1 : (ProdObj (PoolV u D.n s) (ProbeV u D.n s)).token =
      NSA.GermKit.g s1 (fun k => α_pool (q0 k) × β_probe (q0 k)) := hProd.trans (g_reidx q0 _).symm
  have hPool1 : (PoolV u D.n s).token = NSA.GermKit.g s1 (fun k => α_pool (q0 k)) := hPool.trans (g_reidx q0 _).symm
  have hSt1 : (StationV u D.n s i).token = NSA.GermKit.g s1 (fun k => γ_st (q0 k)) := hSt.trans (g_reidx q0 _).symm
  have hProbe1 : (ProbeV u D.n s).token = NSA.GermKit.g s1 (fun k => β_probe (q0 k)) := hProbe.trans (g_reidx q0 _).symm
  obtain ⟨rp, pv, hpv⟩ := hp_exists_pay hS.symm hProd1 W.port
  have hS_r : D.S.token = NSA.GermKit.g rp.stage (fun k => αS (rp k)) := hS.symm.trans (g_reidx rp _).symm
  have hPool_r : (PoolV u D.n s).token = NSA.GermKit.g rp.stage (fun k => α_pool (q0 (rp k))) := hPool1.trans (g_reidx rp _).symm
  have hProbe_r : (ProbeV u D.n s).token = NSA.GermKit.g rp.stage (fun k => β_probe (q0 (rp k))) := hProbe1.trans (g_reidx rp _).symm
  have hSt_r : (StationV u D.n s i).token = NSA.GermKit.g rp.stage (fun k => γ_st (q0 (rp k))) := hSt1.trans (g_reidx rp _).symm
  have hProd_r : (ProdObj (PoolV u D.n s) (ProbeV u D.n s)).token =
      NSA.GermKit.g rp.stage (fun k => α_pool (q0 (rp k)) × β_probe (q0 (rp k))) := hProd1.trans (g_reidx rp _).symm
  have hFst_pay : payload (hpFst (A := PoolV u D.n s) (B := ProbeV u D.n s)) =
      pay rp.stage (fun k => (Port.fst : Port (α_pool (q0 (rp k)) × β_probe (q0 (rp k))) (α_pool (q0 (rp k))))) := by
    let pt := obj_pair_tok (PoolV u D.n s) (ProbeV u D.n s)
    let spt := pt.choose
    let αpt := pt.choose_spec.choose
    let βpt := pt.choose_spec.choose_spec.choose
    have hApt : (PoolV u D.n s).token = NSA.GermKit.g spt αpt := pt.choose_spec.choose_spec.choose_spec.1
    have hBpt : (ProbeV u D.n s).token = NSA.GermKit.g spt βpt := pt.choose_spec.choose_spec.choose_spec.2
    have hraw : payload (hpFst (A := PoolV u D.n s) (B := ProbeV u D.n s)) =
        pay spt (fun k => (Port.fst : Port (αpt k × βpt k) (αpt k))) := by
      unfold hpFst; exact payload_fromPayload _ _
    let ws := spt.joint rp.stage
    let qpt : Reidx spt := Reidx.grow (Stage.le_joint_left spt rp.stage)
    let qrp : Reidx rp.stage := Reidx.grow (Stage.le_joint_right spt rp.stage)
    have eA : (fun k => αpt (qpt k)) =ᶠ[base ws] (fun k => α_pool (q0 (rp (qrp k)))) := by
      apply geq.mp
      change NSA.GermKit.g qpt.stage _ = NSA.GermKit.g qrp.stage _
      rw [g_reidx qpt αpt, ← hApt, hPool_r, g_reidx qrp (fun k => α_pool (q0 (rp k)))]
    have eB : (fun k => βpt (qpt k)) =ᶠ[base ws] (fun k => β_probe (q0 (rp (qrp k)))) := by
      apply geq.mp
      change NSA.GermKit.g qpt.stage _ = NSA.GermKit.g qrp.stage _
      rw [g_reidx qpt βpt, ← hBpt, hProbe_r, g_reidx qrp (fun k => β_probe (q0 (rp k)))]
    rw [hraw, ← pay_reidx qpt, ← pay_reidx qrp]
    apply geq.mpr
    refine (eA.and eB).mono fun k ⟨ea, eb⟩ => ?_
    dsimp only at ea eb
    exact d_mk_eq_of_heq (congrArg₂ Port (congrArg₂ Prod ea eb) ea) (port_fst_heq ea eb)
  have hSnd_pay : payload (hpSnd (A := PoolV u D.n s) (B := ProbeV u D.n s)) =
      pay rp.stage (fun k => (Port.snd : Port (α_pool (q0 (rp k)) × β_probe (q0 (rp k))) (β_probe (q0 (rp k))))) := by
    let pt := obj_pair_tok (PoolV u D.n s) (ProbeV u D.n s)
    let spt := pt.choose
    let αpt := pt.choose_spec.choose
    let βpt := pt.choose_spec.choose_spec.choose
    have hApt : (PoolV u D.n s).token = NSA.GermKit.g spt αpt := pt.choose_spec.choose_spec.choose_spec.1
    have hBpt : (ProbeV u D.n s).token = NSA.GermKit.g spt βpt := pt.choose_spec.choose_spec.choose_spec.2
    have hraw : payload (hpSnd (A := PoolV u D.n s) (B := ProbeV u D.n s)) =
        pay spt (fun k => (Port.snd : Port (αpt k × βpt k) (βpt k))) := by
      unfold hpSnd; exact payload_fromPayload _ _
    let ws := spt.joint rp.stage
    let qpt : Reidx spt := Reidx.grow (Stage.le_joint_left spt rp.stage)
    let qrp : Reidx rp.stage := Reidx.grow (Stage.le_joint_right spt rp.stage)
    have eA : (fun k => αpt (qpt k)) =ᶠ[base ws] (fun k => α_pool (q0 (rp (qrp k)))) := by
      apply geq.mp
      change NSA.GermKit.g qpt.stage _ = NSA.GermKit.g qrp.stage _
      rw [g_reidx qpt αpt, ← hApt, hPool_r, g_reidx qrp (fun k => α_pool (q0 (rp k)))]
    have eB : (fun k => βpt (qpt k)) =ᶠ[base ws] (fun k => β_probe (q0 (rp (qrp k)))) := by
      apply geq.mp
      change NSA.GermKit.g qpt.stage _ = NSA.GermKit.g qrp.stage _
      rw [g_reidx qpt βpt, ← hBpt, hProbe_r, g_reidx qrp (fun k => β_probe (q0 (rp k)))]
    rw [hraw, ← pay_reidx qpt, ← pay_reidx qrp]
    apply geq.mpr
    refine (eA.and eB).mono fun k ⟨ea, eb⟩ => ?_
    dsimp only at ea eb
    exact d_mk_eq_of_heq (congrArg₂ Port (congrArg₂ Prod ea eb) eb) (port_snd_heq ea eb)
  have hPort_pay : payload (PoolV.port u D.n s i) =
      pay rp.stage (fun k => Port.coord (RelayV u (nv (q0 (rp k))) s) i) := by
    have hraw : payload (PoolV.port u D.n s i) =
        pay s0 (fun m => Port.coord (RelayV u (nv m) s) i) := by
      unfold PoolV.port; exact payload_fromPayload _ _
    rw [hraw, ← pay_reidx q0 (fun m => Port.coord (RelayV u (nv m) s) i)]
    exact (pay_reidx rp (fun m => Port.coord (RelayV u (nv (q0 m)) s) i)).symm
  obtain ⟨r1, poolv, hpoolv, hpoolv_eq⟩ :=
    hpSub_pay_compat W.port hpFst hS_r hProd_r hPool_r hpv.symm hFst_pay
  obtain ⟨r2, probev, hprobev, hprobev_eq⟩ :=
    hpSub_pay_compat W.port hpSnd hS_r hProd_r hProbe_r hpv.symm hSnd_pay
  obtain ⟨r3, stv, hstv, hstv_eq⟩ :=
    hpSub_pay_compat W.pool (PoolV.port u D.n s i)
      (hS_r.trans (g_reidx r1 _).symm) (hPool_r.trans (g_reidx r1 _).symm) (hSt_r.trans (g_reidx r1 _).symm)
      hpoolv (by rw [hPort_pay, ← pay_reidx r1])
  let w := r3.stage.joint r2.stage
  let qa : Reidx r3.stage := Reidx.grow (Stage.le_joint_left r3.stage r2.stage)
  let qb : Reidx r2.stage := Reidx.grow (Stage.le_joint_right r3.stage r2.stage)
  have hidx_eq : ∀ᶠ u in full, r1 (r3 (qa (trim w u))) = r2 (qb (trim w u)) :=
    (r1.eqv.and (r3.eqv.and (qa.eqv.and (r2.eqv.and qb.eqv)))).mono fun u ⟨e1, e3, ea, e2, eb⟩ => by
      change r1 (r3 (qa (trim w u))) = r2 (qb (trim w u))
      rw [show qa (trim w u) = trim r3.stage u from ea,
        show r3 (trim r3.stage u) = trim r1.stage u from e3,
        show r1 (trim r1.stage u) = trim rp.stage u from e1,
        show qb (trim w u) = trim r2.stage u from eb,
        show r2 (trim r2.stage u) = trim rp.stage u from e2]
  have hidx_base : (fun k => r1 (r3 (qa k))) =ᶠ[base w] (fun k => r2 (qb k)) := hidx_eq
  have h1_base : (fun k => r1 (r3 (qa k))) =ᶠ[base w] (fun k => r1 (r3 (qa k))) := Eventually.of_forall fun _ => rfl
  have hpoolv_w : ∀ᶠ k in base w, poolv (r3 (qa k)) = (pv (r1 (r3 (qa k)))).sub Port.fst := by
    change ∀ᶠ u in full, _
    exact (qa.eqv.and (r3.eqv.and hpoolv_eq)).mono fun u ⟨ea, e3, h⟩ => by
      change poolv (r3 (qa (trim w u))) = (pv (r1 (r3 (qa (trim w u))))).sub Port.fst
      rw [show qa (trim w u) = trim r3.stage u from ea,
        show r3 (trim r3.stage u) = trim r1.stage u from e3]; exact h
  have hstv_w : ∀ᶠ k in base w, stv (qa k) = (poolv (r3 (qa k))).sub (Port.coord (RelayV u (nv (q0 (rp (r1 (r3 (qa k)))))) s) i) := by
    change ∀ᶠ u in full, _
    exact (qa.eqv.and hstv_eq).mono fun u ⟨ea, h⟩ => by
      change stv (qa (trim w u)) = (poolv (r3 (qa (trim w u)))).sub _
      rw [show qa (trim w u) = trim r3.stage u from ea]; exact h
  have hprobev_w : ∀ᶠ k in base w, probev (qb k) = (pv (r2 (qb k))).sub Port.snd := by
    change ∀ᶠ u in full, _
    exact (qb.eqv.and hprobev_eq).mono fun u ⟨eb, h⟩ => by
      change probev (qb (trim w u)) = (pv (r2 (qb (trim w u)))).sub Port.snd
      rw [show qb (trim w u) = trim r2.stage u from eb]; exact h
  have hprobe_reidx : payload W.probe = pay w (fun k => (pv (r1 (r3 (qa k)))).sub Port.snd) := by
    rw [show W.probe = hpSub W.port hpSnd from rfl, hprobev, ← pay_reidx qb probev]
    apply geq.mpr
    refine (hprobev_w.and hidx_base).mono fun k ⟨hp, hk⟩ => ?_
    dsimp only at hp hk ⊢
    rw [hp]
    generalize r2 (qb k) = b at hk ⊢
    generalize r1 (r3 (qa k)) = a at hk ⊢
    subst hk
    rfl
  refine hpOrth_of_pay
    (hS_r.trans ((g_reidx r1 _).symm.trans ((g_reidx r3 _).symm.trans (g_reidx qa _).symm)))
    (hSt_r.trans ((g_reidx r1 _).symm.trans ((g_reidx r3 _).symm.trans (g_reidx qa _).symm)))
    (hProbe_r.trans ((g_reidx r1 _).symm.trans ((g_reidx r3 _).symm.trans (g_reidx qa _).symm)))
    (hstv.trans (pay_reidx qa stv).symm)
    hprobe_reidx ?_
  refine (hstv_w.and hpoolv_w).mono fun k ⟨hs, hp⟩ => ?_
  rw [hs, hp]
  exact ((Port.fst_orth_snd.sub_left (Port.coord (RelayV u (nv (q0 (rp (r1 (r3 (qa k)))))) s) i)).inside (pv (r1 (r3 (qa k)))))

def both (i : pIndex u) : HP D.S (ProdObj (StationV u D.n s i) (ProbeV u D.n s)) :=
  hpPair (W.station i) W.probe (W.orth_probe i)

def gauge : Gauge D.script :=
  letI := D.nf; letI := D.gal
  { theta := D.arena.theta
    unit := D.arena.theta_unit
    arch := D.arena.theta_arch
    J := pK u D.n s
    port := W.probe
    fits := by
      have hs : 0 < s := W.pos
      have hc : 0 < s * u.L ^ 2 := mul_pos hs (pow_pos (by
        have h1 : (1 : ℝ) < u.base.r := by
          have ht : 0 < u.base.t := by
            have : (0 : ℝ) < u.base.t := lt_of_lt_of_le (Real.exp_pos _) u.base.t_big
            exact_mod_cast this
          have : 1 < 2 ^ u.base.t := Nat.one_lt_two_pow ht.ne'
          exact_mod_cast this
        exact mul_pos (Real.log_pos h1) (by norm_num)) _)
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (s * u.L ^ 2))
      have hpow_germ : ∀ (sn : Stage) (x : Sample → ℝ) (k : ℕ),
          (germ sn x) ^ k = germ sn (fun i => x i ^ k) := by
        intro sn x k
        induction k with
        | zero => simp only [pow_zero]; exact (germ_const sn 1).symm
        | succ k ih => rw [pow_succ, ih]; exact hyMap₂_germ (· * ·) sn _ _
      have habs_nonneg : ∀ (sn : Stage) (x : Sample → ℝ),
          (∀ i, 0 ≤ x i) → |germ sn x| = germ sn x := by
        intro sn x hx
        rw [abs_of_nonneg]
        rw [show (0 : Hy ℝ) = germ sn (fun _ => (0 : ℝ)) from (germ_const sn 0).symm]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall hx)
      refine ⟨m, ?_⟩
      obtain ⟨sn, nv, hnv⟩ := hy_single_germ D.n
      have hlarge : ∀ᶠ k in base sn, (1 : ℝ) ≤ (nv k : ℝ) * (s * u.L ^ 2) := by
        obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / (s * u.L ^ 2))
        have hgt : ∀ᶠ k in base sn, (2 : ℝ) ^ r0 < (nv k : ℝ) := by
          by_contra hnot
          have hle : ∀ᶠ k in base sn, (nv k : ℝ) ≤ (2 : ℝ) ^ r0 :=
            (Ultrafilter.eventually_or (f := uf.map (trim sn))).mp
              (Eventually.of_forall fun k => le_or_gt (nv k : ℝ) ((2 : ℝ) ^ r0))
              |>.resolve_right hnot
          apply D.fits.large
          refine ⟨r0, ?_⟩
          rw [← hnv, show hnatToReal (germ sn nv) = germ sn (fun k => (nv k : ℝ)) from hyMap_germ ..]
          rw [show (1 : Hy ℝ) = germ sn (fun _ => (1 : ℝ)) from (germ_const sn 1).symm,
            show (2 : Hy ℝ) = germ sn (fun _ => (2 : ℝ)) from (germ_const sn 2).symm]
          rw [habs_nonneg sn _ (fun _ => Nat.cast_nonneg _),
            habs_nonneg sn _ (fun _ => by norm_num : ∀ _, (0 : ℝ) ≤ 1),
            habs_nonneg sn _ (fun _ => by norm_num : ∀ _, (0 : ℝ) ≤ 2)]
          change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) ((hyMap₂ max (germ sn _) (germ sn _)) ^ r0) (germ sn _))
          rw [hyMap₂_germ, hpow_germ, hyMap₂_germ, hyPred₂_iff]
          exact hle.mono fun k hk => by rw [max_self, mul_one]; exact hk
        refine hgt.mono fun k hk => ?_
        have h1 : 1 / (s * u.L ^ 2) ≤ (2 : ℝ) ^ r0 :=
          hr0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := r0)).le)
        have h2 : 1 / (s * u.L ^ 2) ≤ (nv k : ℝ) := h1.trans hk.le
        exact (div_le_iff₀ hc).mp h2
      change |hnatToReal (pK u D.n s)| ≤ max 2 |2| ^ m * |hnatToReal D.n|
      rw [← hnv]
      have hkd : pK u (germ sn nv) s = germ sn (fun k => upDy ((nv k : ℝ) * (s * u.L ^ 2))) :=
        hyMap_germ ..
      rw [hkd,
        show hnatToReal (germ sn (fun k => upDy ((nv k : ℝ) * (s * u.L ^ 2)))) =
          germ sn (fun k => (upDy ((nv k : ℝ) * (s * u.L ^ 2)) : ℝ)) from hyMap_germ ..,
        show hnatToReal (germ sn nv) = germ sn (fun k => (nv k : ℝ)) from hyMap_germ ..,
        show (2 : Hy ℝ) = germ sn (fun _ => (2 : ℝ)) from (germ_const sn 2).symm]
      rw [habs_nonneg sn _ (fun _ => Nat.cast_nonneg _),
        habs_nonneg sn _ (fun _ => Nat.cast_nonneg _),
        habs_nonneg sn _ (fun _ => by norm_num : ∀ _, (0 : ℝ) ≤ 2)]
      change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) ((hyMap₂ max (germ sn _) (germ sn _)) ^ m) (germ sn _))
      rw [hyMap₂_germ, hpow_germ, hyMap₂_germ, hyPred₂_iff]
      refine hlarge.mono fun k hk => ?_
      have hup := (upDySpec ((nv k : ℝ) * (s * u.L ^ 2))).property.2.2
      have hle1 : (upDy ((nv k : ℝ) * (s * u.L ^ 2)) : ℝ) ≤ 2 * ((nv k : ℝ) * (s * u.L ^ 2)) := by
        simpa only [upDy, max_eq_right hk] using hup
      have h2 : 2 * (s * u.L ^ 2) ≤ (2 : ℝ) ^ m := by
        calc 2 * (s * u.L ^ 2) ≤ (m : ℝ) := hm.le
          _ ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      rw [max_self]
      calc (upDy ((nv k : ℝ) * (s * u.L ^ 2)) : ℝ)
          ≤ 2 * (s * u.L ^ 2) * (nv k : ℝ) := by linarith
        _ ≤ (2 : ℝ) ^ m * (nv k : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _) }

def testF (J : letI := D.nf; letI := D.gal; ArchKitV D.arena) {M : Type} (l : LayoutV u M) (β : M → ℤ) (t : pΓ u) : D.script.R :=
  letI := D.nf; letI := D.gal
  Op.inflate (W.station none) (J.torTest (pLvl u none) _ t (gatesV D.arena l (pLvl_dvd u _) β))

def testO (J : letI := D.nf; letI := D.gal; ArchKitV D.arena) {M : Type} (l : LayoutV u M) (i : Fin (pCap u)) (β : M → ℤ) (e : Fin u.dim) : D.script.R :=
  letI := D.nf; letI := D.gal
  Op.inflate (W.both (some i)) (J.formalTest (pLvl u (some i)) _ _ e (gatesV D.arena l (pLvl_dvd u _) β))

end WorkshopV

/-! ## MatrixKitV Specifications (ShaAV.SF.Jets.MatrixKit) -/

section
variable {S A : Obj.{0}} {K : Type} [Field K]

def OnPort (p : HP S A) (X : Op S K Gate) : Prop :=
  ∃ C, Op.inflate p C = X

variable [HIdx S]

def TwoWay (n : Hy ℕ) [NumberField K] (X : Op S K Gate) : Prop :=
  IsUnit X ∧ Op.Rat n X ∧ Op.Rat n (Ring.inverse X)

structure Eligible [NumberField K] (n : Hy ℕ) (safe : Subgroup Gate) (X : Op S K Gate) : Prop where
  unit : IsUnit X
  rat : Op.Rat n X
  supp : Op.Supported X safe
  inv_supp : Op.Supported (Ring.inverse X) safe
  factor : ∃ L C R : Op S K Gate, TwoWay n L ∧ TwoWay n R ∧
    Op.Rat n C ∧ Op.Pure C ∧ IsUnit C ∧ X = L * C * R

def At {q : Nat.Primes} (v : FinEmb K q) (X : Op S K Gate) : Prop :=
  Op.Local v X ∧ Op.Local v (Ring.inverse X)

def Clears [NumberField K] (n : Hy ℕ) (c : ℝ) (X : Op S K Gate) : Prop :=
  ∃ x : Hy K, x ≠ 0 ∧
    let Y : Op S K Gate := Op.scalar x
    Op.Good n Y ∧ Op.cost n Y ≤ c ∧ Op.Good n (Y * X) ∧ Op.cost n (Y * X) ≤ c

def Low [NumberField K] (n : Hy ℕ) (ε : ℝ) (X : Op S K Gate) : Prop :=
  ∃ L F R : Op S K Gate, Op.Rat n L ∧ Op.Rat n F ∧ Op.Rat n R ∧
    Op.Pure F ∧ Op.rank F ≤ ε ∧ X = L * F * R

structure Plain [NumberField K] (n : Hy ℕ) (p : HP S A) (X : Op S K Gate) : Prop where
  onPort : OnPort p X
  pure : Op.Pure X
  rat : Op.Rat n X
  unit : IsUnit X

end

def band (n : Hy ℕ) (s : ℝ) : Hy ℕ := hnceil (std (20 * s) * hnatToReal n)

def lowRows {A : Obj.{0}} {k : Hy ℕ} (p : HP A (HFin k)) (h : Hy ℕ) : IPred A := by
  classical
  let s := (support A.token).joint ((support (germEquiv ℕ k)).joint (support (germEquiv ℕ h)))
  let pα := support_le (d := A.token) (j := s) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ k) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let ph := support_le (d := germEquiv ℕ h) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  let α := pα.choose; have hα := pα.choose_spec
  let kv := pk.choose; have hk := pk.choose_spec
  let hv := ph.choose
  have hP : (HP A (HFin k)).token = NSA.GermKit.g s (fun r => Port (α r) (Fin (kv r))) := by
    rw [HP, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hα, ← hk]; rfl
  have hPred : (IPred A).token = NSA.GermKit.g s (fun r => α r → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, ← hα]; rfl
  let pp := exists_pay ((tok_payload p).trans hP)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  let d := pay rp.stage (fun r x => hv (rp r) ≤ ((pv r).get x).val)
  exact fromPayload _ d ((tok_pay ..).trans ((g_reidx rp (fun r => α r → Prop)).trans hPred.symm))

open Classical in
def permV (D : ActDataV u) {M : Type} (l : LayoutV u M) (σ : D.script.Br) : Gate :=
  letI := D.nf; letI := D.gal
  if σ ∈ D.arena.active then l.perm (D.arena.action σ).toEquiv else l.dummyGate

def tinyV (u : ParamV) : ℝ := 1 / u.P ^ (20 * Param.A)

def hvalOfPort {D : ActDataV u} {k : Hy ℕ} (p : HP D.S (HFin k)) (x : D.S) : Hy ℕ :=
  hval (p x)

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def TriV (X : D.script.R) : Prop :=
  letI := D.nf
  ∀ x y g, Op.coeff X x y g ≠ 0 → hvalOfPort W.probe x ≤ hvalOfPort W.probe y

def TotalV (X : D.script.R) : Prop :=
  letI := D.nf
  ∀ x y g, Op.coeff X x y g ≠ 0 →
    hvalOfPort W.fl y + hvalOfPort W.probe x ≤ hvalOfPort W.fl x + hvalOfPort W.probe y

def OverflowV (X : D.script.R) : Prop :=
  letI := D.nf
  ∀ x y g, Op.coeff X x y g ≠ 0 →
    pJ u D.n s none + hvalOfPort W.probe x ≤ hvalOfPort W.fl x + hvalOfPort W.probe y

structure SideV (X : D.script.R) : Prop where
  plain : letI := D.nf; letI := D.idx; Plain D.n W.port X
  tri : TriV W X
  diag : letI := D.nf; ∀ x y g, Op.coeff X x y g ≠ 0 → W.fl x = W.fl y

variable {M : Type} (J : letI := D.nf; letI := D.gal; ArchKitV D.arena) (l : LayoutV u M)
variable (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)

def StepV (X Y : D.script.R) : Prop :=
  letI := D.nf; letI := D.gal; letI := D.idx
  (∃ (i : Fin (pCap u)) (e : Fin u.dim), ∃ P Q, SideV W P ∧ SideV W Q ∧
    Low D.n (tinyV u) (Y - (P * W.testO J l i (S.β (some i)) e * Q) * X)) ∨
  (∃ Q : D.script.R, OnPort W.port Q ∧ Op.Pure Q ∧ Op.Rat D.n Q ∧
    TriV W Q ∧ TotalV W Q ∧ OverflowV W (Y - Q * X))

structure CloseV (A B : D.script.R) : Prop where
  finalEligible : letI := D.nf; letI := D.idx; Eligible D.n l.safe B
  via : letI := D.nf; letI := D.idx
    ∃ X : ℕ → D.script.R, X 0 = A ∧ X (2 * u.dim * (pCap u + 1)) = B ∧
      (∀ i, Eligible D.n l.safe (X i) ∧ TriV W (X i)) ∧
      (∀ i, i < 2 * u.dim * (pCap u + 1) → StepV W J l S (X i) (X (i + 1)))

def GaugeBridgeV (B : D.script.Bop) {q : Nat.Primes}
    (w : letI := D.nf; FinEmb D.K q) : Prop :=
  letI := D.nf; letI := D.gal; letI := D.idx
  ∃ X : D.script.Bop,
    (∀ σ, CloseV W J l S (B σ) (X σ)) ∧
    (∀ σ, At (D.script.emb w σ) (X σ)) ∧
    (¬ S.Involved w → X = B) ∧
    ∃ C : ℕ → D.script.Bop, (∀ r, Script.Bop.Local (C r) w ∧ Script.Bop.BlockConst (C r) w) ∧
      (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * W.gauge.G r) * X = W.gauge.G 0

structure EndpointV (σ : D.script.Br) (t : pIndex u → pΓ u) (X : D.script.R) : Prop where
  eligible : letI := D.nf; letI := D.idx; Eligible D.n l.safe X
  onPool : letI := D.nf; OnPort W.pool X
  approx : letI := D.nf; letI := D.gal; letI := D.idx
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      Low D.n (tinyV u)
        (X * Op.gate (permV D l σ) * Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) -
          P * (Op.gate (l.shift (fun m => -(S.β none m • t none))) *
            W.testF J l (S.β none) (t none)) * Q)

structure TranslateV (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p) (V : D.script.R) : Prop where
  plain : letI := D.nf; letI := D.idx; Plain D.n W.probe V
  inv_pure : letI := D.nf; letI := D.idx; Op.Pure (Ring.inverse V)
  here : letI := D.nf; letI := D.idx; At v V
  narrow : letI := D.nf; letI := D.idx
    ∃ Q : D.script.R, Op.Local v Q ∧ Op.Pure Q ∧ Op.DivAt D.n v (10 * s * u.P) (V - Q) ∧
      ∀ x y g, Op.coeff Q x y g ≠ 0 → hvalOfPort W.probe x ≤ hvalOfPort W.probe y + band D.n s

def PBridgeV (B : D.script.R) (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p)
    (σ : D.script.Br) (t : pIndex u → pΓ u) : Prop :=
  letI := D.nf; letI := D.gal; letI := D.idx
  ∃ X Y Z V : D.script.R,
    EndpointV W J l S σ t X ∧ At v X ∧
    CloseV W J l S B Y ∧ At v Y ∧
    CloseV W J l S X Z ∧ At v Z ∧
    TranslateV W v V ∧
    Op.DivAt D.n v (10 * s * u.P) (Op.mask (lowRows W.probe (band D.n s)) * (V * Y - Z * V))

structure SpecsV (B : D.script.Bop) : Prop where
  eligible (σ) : letI := D.nf; letI := D.idx; Eligible D.n l.safe (B σ)
  onPool (σ) : letI := D.nf; OnPort W.pool (B σ)
  clears (σ) : letI := D.nf; letI := D.idx; Clears D.n (s * u.X ^ 39) (B σ)
  idle : letI := D.nf; letI := D.gal; letI := D.idx
    S.z = (fun _ _ => D.arena.zero.zero) → ∀ σ, B σ = Op.gate ((permV D l σ)⁻¹)
  inactive : letI := D.nf; letI := D.gal; letI := D.idx
    ∀ σ, σ ∉ D.arena.active → B σ = Op.gate ((permV D l σ)⁻¹)
  ram : letI := D.nf; letI := D.gal
    ∀ q, D.arena.Hot q → ∀ w : FinEmb D.K q, GaugeBridgeV W J l S B w
  atP (σ) (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p) : letI := D.nf; letI := D.idx; At v (B σ)
  bridge : letI := D.nf; letI := D.gal
    ∀ w σ t, S.Hit w σ t → PBridgeV W J l S (B σ) (D.script.emb w σ) σ t

structure MatrixKitV (D : ActDataV u) where
  arch : letI := D.nf; letI := D.gal; ArchKitV D.arena
  idle (M : Type) : letI := D.nf; letI := D.gal; ∃ S : SwitchV D.arena M, S.z = fun _ _ => D.arena.zero.zero
  switch {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) :
    ∃ B, SpecsV W arch l S B

end Jets

/-! ## ArenaV Offsets, Prepared, HasKit, and ArenaTheory (SF.Switches, SF.ArenaImpossible) -/

namespace ArenaV
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K] (B : ArenaV u K)

abbrev Offsets := VPlace K B.p → Fin u.d → pΓ u

def target {M : Type} (q : B.Offsets) (x : M → pBox u) (b : M → Fin u.r) (τ : pΓ u)
    (ℓ : Bool) (w : FinEmb K B.p) (m : M) : pΓ u :=
  horizV (q (VPlace.mk w)) (x m) + (if ℓ then (b m : ℕ) • τ else 0)

def Prepared (q : B.Offsets) : Prop :=
  ∀ e, IsEdgeV e →
    ∀ (τ : pΓ u) (M : Type) (x : M → pBox u) (z : M → pΓ u) (b : M → Fin u.r),
    ∃ S : SwitchV B M, ∀ ℓ : Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m => tagV (q v) e (x m) (z m) (b m))

def HasKit (B : ArenaV u K) : Prop :=
  ∀ sp : Spectator, Nonempty (Jets.MatrixKitV ({ sp with K := K, nf := inferInstance, gal := inferInstance, arena := B } : ActDataV u))

end ArenaV

/-- Verbatim ArenaTheory interface (OAI/NumberTheory/ShaAV/SF/ArenaImpossible.lean). -/
class ArenaTheory : Prop where
  limit : ∃ C : ℝ, ∀ u : ParamV, C ≤ u.L →
    ∀ (K : Amb) [NumberField K] [IsGalois ℚ K] (B : ArenaV u K),
      B.HasKit → ∀ q : B.Offsets, ¬ B.Prepared q

end Conjectures.Bsd.ShaAvArenaV2
