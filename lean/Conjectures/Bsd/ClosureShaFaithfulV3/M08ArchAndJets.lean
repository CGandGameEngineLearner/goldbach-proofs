import Conjectures.Bsd.ClosureShaFaithfulV3.M07RebuildOpsCross

/-!
Pure no-sugar, transparent Green, Arena, ActData, Switch (full Jets.Arena),
Warp (Direct.Warp), Jets.{ArchKit,Pool,Workshop}, Tape.{Fresh,Auto,Recipe,Calibrated,blocks,offset},
Arch.{Seed,Prepared}, and ArchTheory (Pillar 6).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology Classical
open scoped BigOperators
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.NSA Conjectures.Bsd.ShaFaithfulV3.EC

/-! ## Green Heights (Green.Base) -/

def Defined (E : Geo) (K : Amb) : AddSubgroup Pt where
  carrier := {P | ∀ g : AutC, Fixes g K → E.auto g P = P}
  zero_mem' := fun _ _ => map_zero _; add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
  neg_mem' := fun hx g hg => by rw [map_neg, hx g hg]

def placeOf (K : Amb) (w : ECWorld) : Place K :=
  match w with
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_, e.toRingHom.comp K.val.toRingHom⟩

def asum : (ECWorld → ℝ) →ₗ[ℝ] ℝ := Classical.epsilon fun l =>
  ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
    l (fun w => f (placeOf K w)) = psum f

def green (E : Geo) (w : ECWorld) (P : Pt) : ℝ :=
  if P = 0 then 1 else E.delta w P

def ecHeight (E : Geo) (P : Pt) : ℝ :=
  -asum (fun w => Real.log (green E w P))

/-! ## Arena, ActData, and Switches (Jets.Arena, ActData, Switches) -/

structure Arena (E : Geo) (u : Param) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_good : E.Good p
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q), letI : Fact q.val.Prime := ⟨q.property⟩; ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_good : ∀ q ∉ exc, E.Good q
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  grid_le : grid u.D ≤ Defined E K
  iso : u.Γ ≃+ Grid u.D
  b15 : Pt
  b15_mem : b15 ∈ Defined E K
  b15_order : addOrderOf b15 = 15
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ

namespace Arena

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K] (B : Arena E u K)

def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta

def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬ Unram K q

def Avoid (z : Pt) : Prop :=
  ∀ (q : Nat.Primes), q = B.p ∨ B.Hot q →
    ∀ (e : ℂ ≃+* Cp q) (k : ℕ), E.delta (.fin e) ((2 ^ k : ℕ) • z) = 1

def Follows {q : Nat.Primes} (w : FinEmb K q) (τ : Gal(K/ℚ)) (z : Gal(K/ℚ) → Pt) : Prop :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  ∃ (e : ℂ ≃+* Cp q) (_ : ∀ x : K, e x = w (τ x))
    (L : Amb) (_ : K ≤ L) (A : Pt) (_ : A ∈ Defined E L) (g : Gal(K/ℚ) → AutC),
    Fixes (g τ) L ∧
    (∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → z σ - z τ = E.auto (g σ) A - A) ∧
    ∀ x ∈ L, ‖e x‖ ≤ 1 →
      ∃ f : Polynomial ℂ, (∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → f.eval (B.h σ : ℂ) = g σ x

def Light (z : u.Index → Gal(K/ℚ) → Pt) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1 : ℝ) else 0)
      ≤ u.P ^ Param.A

end Arena

structure ActData (E : Geo) (u : Param) extends Spectator where
  K : Amb
  nf : NumberField K
  gal : IsGalois ℚ K
  arena : letI := nf; letI := gal; Arena E u K

def ActData.script {E : Geo} {u : Param} (a : ActData E u) : Script where
  K := a.K
  field := inferInstance
  numberField := a.nf
  galois := a.gal
  S := a.S
  n := a.n
  idx := a.idx
  ne := a.ne
  fits := a.fits

structure Switch {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (M : Type) where
  β : u.Index → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : u.Index → Gal(K/ℚ) → Pt
  z_mem : ∀ i σ, z i σ ∈ Defined E K
  z_height : ∀ i σ, ecHeight E (z i σ) ≤ u.allowance i
  b : Pt
  b_mem : b ∈ Defined E K
  b_tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  avoid_z : ∀ i σ, B.Avoid (b + u.lvl i • z i σ)
  light : B.Light z
  follows : ∀ (q : Nat.Primes), B.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)) (i : u.Index),
      (∀ σ, IsInertia w (σ * τ⁻¹) → z i σ = z i τ) ∨
      B.Follows w τ (z i)

namespace Switch

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
  {B : Arena E u K} {M T : Type} (S : Switch B M)

def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : u.Index → u.Γ) : Prop :=
  ∃ e : ℂ ≃+* Cp B.p, (∀ x : K, e x = w (σ x)) ∧
    ∀ i, E.delta (.fin e) (S.z i σ - (B.iso (t i)).val) < 1

def CanShift (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (a : M → T) (sh : M → u.Γ) : Prop :=
  ∃ t : u.Index → u.Γ, S.Hit w σ t ∧ ∃ χ : T → u.Γ, ∀ m,
    sh m = B.action σ (-(∑ i : u.Index, S.β i m • t i)) + χ (a m)

structure Realizes (ev : Finset (FinEmb K B.p))
    (sh : FinEmb K B.p → M → u.Γ) (a : VPlace K B.p → M → T) : Prop where
  mass : (Nat.card (FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.X ^ 40)
  branches (w) : w ∈ ev → ∃ A : Finset Gal(K/ℚ),
    (1 - 1 / u.X) * (Nat.card Gal(K/ℚ) : ℝ) ≤ A.card ∧
    ∀ σ ∈ A, S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)

end Switch

abbrev Arena.Offsets {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) := VPlace K B.p → Fin u.d → u.Γ

def Arena.target {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (q : B.Offsets) {M : Type} (x : M → u.Box) (b : M → Fin u.r) (τ : u.Γ)
    (ℓ : Bool) (w : FinEmb K B.p) (m : M) : u.Γ :=
  horiz (q (VPlace.mk w)) (x m) + (if ℓ then (b m : ℕ) • τ else 0)

def Arena.Prepared {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (q : B.Offsets) : Prop :=
  ∀ e, IsEdge e →
    ∀ (τ : u.Γ) (M : Type) (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r),
    ∃ S : Switch B M, ∀ ℓ : Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m => tag (q v) e (x m) (z m) (b m))

/-! ## Transport of Flags by Endomorphisms (Direct.Warp) -/

def Stage.Obj.Hom.rIso {C : Stage} [C.Full] {V : C.Obj}
    (f : Stage.Obj.Hom V V) (hf : Function.Bijective f) :
    RIso V.Cut V.Cut :=
  { toOrderIso :=
      { toFun := f.map
        invFun := f.comap
        left_inv := fun U => by
          apply Stage.Obj.Cut.sg_injective
          ext x
          constructor
          · rintro ⟨y, hy, heq⟩
            have hyx : y = x := hf.1 heq
            exact hyx ▸ hy
          · intro hx
            exact ⟨x, hx, rfl⟩
        right_inv := fun U => by
          apply Stage.Obj.Cut.sg_injective
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            obtain ⟨x, rfl⟩ := hf.2 y
            exact ⟨x, hy, rfl⟩
        map_rel_iff' := fun {U V'} => by
          constructor
          · intro h x hx
            have hfx : f x ∈ U.sg.map f.toAdd := ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hyx⟩ := h hfx
            exact (hf.1 hyx) ▸ hy
          · intro h y hy
            obtain ⟨x, hx, rfl⟩ := hy
            exact ⟨x, h hx, rfl⟩ }
    len_eq := fun U => by
      obtain ⟨_, hfeq, ⟨G, hG⟩⟩ := f.isHom
      let W : AddSubgroup (V.α × V.α) := G.sg ⊓ U.sg.comap (AddMonoidHom.fst V V)
      have hW_adm : C.adm (C.mp V.mark V.mark) W :=
        C.adm_inf _ G.adm (C.adm_comap (C.wfst V.mark V.mark) U.adm)
      have hmap_snd : W.map (AddMonoidHom.snd V V) = (f.map U).sg := by
        ext y; constructor
        · rintro ⟨⟨x, y'⟩, ⟨hgr, hx⟩, rfl⟩
          have hy : y' = f x := by simpa [hfeq] using (hG (x, y')).mp hgr
          exact ⟨x, hx, hy.symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(x, f x), ⟨(hG (x, f x)).mpr rfl, hx⟩, rfl⟩
      have hker_snd : W ⊓ (AddMonoidHom.snd V V).ker = ⊥ :=
        le_antisymm (fun p hp => by
          have hp2 : p.2 = 0 := hp.2
          have hgr : p.2 = f p.1 := by simpa [hfeq] using (hG p).mp hp.1.1
          have hp1 : p.1 = 0 := hf.1 (by rw [← hgr, hp2, map_zero])
          exact Prod.ext hp1 hp2) bot_le
      have hmap_fst : W.map (AddMonoidHom.fst V V) = U.sg := by
        ext x; constructor
        · rintro ⟨⟨x', y⟩, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx
          exact ⟨(x, f x), ⟨(hG (x, f x)).mpr rfl, hx⟩, rfl⟩
      have hker_fst : W ⊓ (AddMonoidHom.fst V V).ker = ⊥ :=
        le_antisymm (fun p hp => by
          have hp1 : p.1 = 0 := hp.2
          have hgr : p.2 = f p.1 := by simpa [hfeq] using (hG p).mp hp.1.1
          have hp2 : p.2 = 0 := by rw [hgr, hp1, map_zero]
          exact Prod.ext hp1 hp2) bot_le
      have h1 := C.wt_map (C.wsnd V.mark V.mark) hW_adm
      rw [hmap_snd, hker_snd, C.wt_bot, add_zero] at h1
      have h2 := C.wt_map (C.wfst V.mark V.mark) hW_adm
      rw [hmap_fst, hker_fst, C.wt_bot, add_zero] at h2
      exact h1.trans h2.symm }

def warpIso {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V) :
    RIso V.Cut V.Cut :=
  if h : Function.Bijective f then f.rIso h else RIso.refl V.Cut

def warp {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj} (f : Stage.Obj.Hom V V) :
    F V.Cut → F V.Cut :=
  push (warpIso f)

def unwarp {C : Stage} [C.Full] [FlagTheory.{1}] {V : C.Obj} (f : Stage.Obj.Hom V V) :
    F V.Cut → F V.Cut :=
  push (warpIso f).symm

/-! ## Direct Blocks (Direct.Blocks, Tape.Blocks) -/

structure Blocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace Blocks
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

def flag [FlagTheory.{1}] {L : Type 1} [RankLat L] {ι : Type} [Fintype ι]
    (b : Blocks L ι) (s : ι → ℝ) : F L :=
  assemble (F L) fun r => b.mask {i | r ≤ s i}

end Blocks

/-! ## Jets.{ArchKit, Pool, Workshop} -/

namespace Param

def jScale (u : Param) (s : ℝ) : u.Index → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ Param.C / (u.D : ℝ) ^ 2

def k (u : Param) (n : HNat) (s : ℝ) : HNat := dyLen n (s * u.L ^ 2)
def j (u : Param) (n : HNat) (s : ℝ) (i : u.Index) : HNat := dyLen n (u.jScale s i)

end Param

namespace Jets

noncomputable instance instFintypeGrid (n : ℕ) [NeZero n] : Fintype (Grid n) :=
  (((AddCircle.finite_torsion (1 : ℝ) (NeZero.pos n)).prod
    (AddCircle.finite_torsion (1 : ℝ) (NeZero.pos n))).subset
    fun p hp => ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩).fintype

abbrev Coord (d j : ℕ) := Grid d × Fin j

def Localizes (E : Geo) (u : Param) {d : ℕ} {ι : Type} [Fintype ι]
    (point : ι → Grid d) (t : Pt) (ε τ R : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ e : AutC,
    ∃ src dst : Grid d → Grid u.D,
      (t = 0 → src = dst) ∧
      (∀ g : Grid d, dist (E.auto e g.val) (src g : Pt) ≤ R) ∧
      (∀ g : Grid d, dist (E.auto e (g.val + t)) (dst g : Pt) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
        ∀ x y,
          ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤ Real.exp (-τ)

structure LocParams (u : Param) (d j k : ℕ) (ε τ R : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_lt : ε < 1
  tau_pos : 0 < τ
  radius_pos : 0 < R
  mesh : u.L * (τ + (j + (k : ℝ)) * u.L) ≤ ε ^ 3 * R ^ 2 * j * (d : ℝ) ^ 2

structure TorGood {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (d j : ℕ) [NeZero d] (t : u.Γ)
    (M : Matrix (Coord d j) (Coord d j) K) : Prop where
  rank : M.rank = Fintype.card (Coord d j)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (j * u.L ^ 2)

structure FormalGood {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (_B : Arena E u K) (d j k : ℕ) [NeZero d]
    (M : Matrix (Coord d j × Fin k) (Coord d j × Fin k) K) : Prop where
  rank : M.rank = Fintype.card (Coord d j × Fin k)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (((j : ℝ) + y.2.val - x.2.val) * u.L ^ 2)
  tri : ∀ x y : Coord d j × Fin k, y.2 < x.2 → M x y = 0

structure ArchKit {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) where
  tor (d j : ℕ) (t : u.Γ) : Matrix (Coord d j) (Coord d j) K
  formal (d j k : ℕ) : Matrix (Coord d j × Fin k) (Coord d j × Fin k) K
  tor_good : ∀ d j [NeZero d], d ∣ u.D → (∃ n : ℕ, j = 2 ^ n) →
    ∀ t, TorGood B d j t (tor d j t)
  formal_good : ∀ d j [NeZero d], d ∣ u.D → (∃ n : ℕ, j = 2 ^ n) →
    ∀ k, FormalGood B d j k (formal d j k)

def PoolStd (u : Param) (n : ℕ) (s : ℝ) : Type :=
  ∀ i : u.Index, Coord (u.lvl i) (upDy ((n : ℝ) * u.jScale s i))

def Pool (u : Param) (n : HNat) (s : ℝ) : Obj.{0} :=
  let j := (GermKit.g_surj _ (hyEquivG ℕ n)).choose
  let x := (GermKit.g_surj _ (hyEquivG ℕ n)).choose_spec.choose
  objOfSeq j fun w => PoolStd u (x w) s

abbrev Probe (u : Param) (n : HNat) (s : ℝ) : Obj.{0} := HFin (u.k n s)

def gates {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) {M : Type} (l : Layout u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm ⟨q.val, by
    obtain ⟨c, hc⟩ := hd
    have hq : d • q.val = 0 := q.property
    show u.D • q.val = 0
    rw [hc, mul_comm, mul_smul, hq, smul_zero]⟩)

structure Workshop {E : Geo} {u : Param} (D : ActData E u) (s : ℝ) where
  pos : 0 < s
  port : Pas.HP D.S (ProdObj (Pool u D.n s) (Probe u D.n s))
  probePort : Pas.HP D.S (Probe u D.n s)
  stationPort (i : u.Index) : Pas.HP D.S (ProdObj (fixed (Grid (u.lvl i))) (HFin (u.j D.n s i)))
  torOp (J : letI := D.nf; letI := D.gal; ArchKit D.arena) (i : u.Index) (t : u.Γ) :
    letI := D.script.field; letI := D.script.idx
    Op (ProdObj (fixed (Grid (u.lvl i))) (HFin (u.j D.n s i))) D.K Gate
  formalOp (J : letI := D.nf; letI := D.gal; ArchKit D.arena) (i : u.Index) :
    letI := D.script.field; letI := D.script.idx
    Op (ProdObj (ProdObj (fixed (Grid (u.lvl i))) (HFin (u.j D.n s i))) (Probe u D.n s)) D.K Gate
  twistOp (i : u.Index) (g : Grid (u.lvl i) → Gate) :
    letI := D.script.field; letI := D.script.idx
    Op (ProdObj (fixed (Grid (u.lvl i))) (HFin (u.j D.n s i))) D.K Gate
  bothPort (i : u.Index) :
    Pas.HP D.S (ProdObj (ProdObj (fixed (Grid (u.lvl i))) (HFin (u.j D.n s i))) (Probe u D.n s))

namespace Workshop
variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ} (W : Workshop D s)

def testF (J : letI := D.nf; letI := D.gal; ArchKit D.arena)
    {M : Type} (l : Layout u M) (β : M → ℤ) (x : u.Γ) : D.script.R :=
  letI := D.script.field; letI : HIdx D.S := D.script.idx
  letI := D.nf; letI := D.gal
  have hd : u.lvl none ∣ u.D := by
    change u.dF ∣ u.D
    change (2 ^ u.t) ^ 5 ∣ 2 ^ (100 * Param.B * u.t)
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by change u.t * 5 ≤ 100 * 200000000 * u.t; omega)
  let g := gates D.arena l hd β
  let tw := fun g' => Op.inflate (W.stationPort none) (W.twistOp none g')
  let body := Op.inflate (W.stationPort none) (W.torOp J none x)
  Op.mul (Op.mul (tw (fun q => (g q)⁻¹)) body) (tw g)

def testO (J : letI := D.nf; letI := D.gal; ArchKit D.arena)
    {M : Type} (l : Layout u M) (i : Fin u.cap) (β : M → ℤ) : D.script.R :=
  letI := D.script.field; letI : HIdx D.S := D.script.idx
  letI := D.nf; letI := D.gal
  have hd : u.lvl (some i) ∣ u.D := dvd_refl _
  let g := gates D.arena l hd β
  let tw := fun g' => Op.inflate (W.stationPort (some i)) (W.twistOp (some i) g')
  let body := Op.inflate (W.bothPort (some i)) (W.formalOp J (some i))
  Op.mul (Op.mul (tw (fun q => (g q)⁻¹)) body) (tw g)

def label (N : ℕ) [NeZero N] : (ArrFixed D.S (Fin N)).El :=
  labelMap N (u.k D.n s) W.probePort

def offset {S : Square D.script} [FlagTheory.{1}] (t : Tape S) [t.Register]
    (N : ℕ) [NeZero N] :
    letI := t.fullR; F t.Cut :=
  letI := t.fullR; letI := D.script.field; letI := D.script.idx
  assemble (F t.Cut) fun r => (t.act (Op.blocksFixed (W.label N) {i | r ≤ tilt N i})).range

end Workshop

/-! ### Verbatim Jets.MatrixKit Eligible (OAI Jets/MatrixKit.lean:28-72) -/

def OnPort {S A : Obj.{0}} [HIdx S] {K : Type} [Field K] (p : Pas.HP S A) (X : Op S K Gate) : Prop :=
  ∃ C, Op.inflate p C = X

def TwoWay {S : Obj.{0}} {K : Type} [Field K] [HIdx S] (n : HNat) (X : Op S K Gate) : Prop :=
  (∃ Y : Op S K Gate, Op.mul X Y = Op.one ∧ Op.mul Y X = Op.one) ∧
    Op.Rat n X ∧
    (∃ Y : Op S K Gate, Op.mul X Y = Op.one ∧ Op.mul Y X = Op.one ∧ Op.Rat n Y)

/-- Full verbatim Eligible structure (OAI Jets/MatrixKit.lean:38-43; replaces simplified M09 proxy). -/
structure Eligible {S : Obj.{0}} {K : Type} [Field K] [HIdx S]
    (n : HNat) (safe : Subgroup Gate) (X : Op S K Gate) : Prop where
  inv_unit : ∃ inv : Op S K Gate, Op.mul X inv = Op.one ∧ Op.mul inv X = Op.one ∧
    Op.Supported inv (safe : Set Gate)
  rat : Op.Rat n X
  supp : Op.Supported X (safe : Set Gate)
  factor : ∃ L C R : Op S K Gate, TwoWay n L ∧ TwoWay n R ∧
    Op.Rat n C ∧ Op.Pure C ∧
    (∃ Cinv : Op S K Gate, Op.mul C Cinv = Op.one ∧ Op.mul Cinv C = Op.one) ∧
    X = Op.mul (Op.mul L C) R

def Layout.safe {u : Param} {M : Type} (l : Layout u M) : Subgroup Gate where
  carrier := {g | ∀ x, l.mark.toFun (g.perm x) = l.mark.toFun x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh x => by
    change l.mark.toFun (h.perm (g.perm x)) = l.mark.toFun x
    exact (hh (g.perm x)).trans (hg x)
  inv_mem' := fun {g} hg x => by
    have h := hg (g⁻¹.perm x)
    have hmul : g.perm (g⁻¹.perm x) = x := g.perm.apply_symm_apply x
    rw [hmul] at h
    exact h.symm

end Jets

/-! ## Arch Interface and ArchTheory (Pillar 6, Arch.Interface) -/

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

def Fresh {A : Obj.{0}} (p : Pas.HP D.S A) (X : t.Cut) : Prop :=
  letI := D.field; letI := D.idx
  ∀ ⦃f : D.R⦄, Op.Rat D.n f → Op.Pure f → Op.OnPort p f → t.Stable f X

structure Auto (I : Set ℕ) (f : D.R) : Prop where
  good : letI := D.field; Op.Good D.n f
  supp : letI := D.field; Op.Supported f {g | g.On I}
  bij : Function.Bijective (t.act f).toAdd

variable [FlagTheory.{1}] (m : letI := t.fullR; Meter (F t.Cut))

inductive Recipe (I : Set ℕ) : t.Cut → Prop
  | top : letI := t.fullR; Recipe I ⊤
  | bot : letI := t.fullR; Recipe I ⊥
  | ray {z : Chamber} (hz : z.On I) (r : ℝ) :
      letI := t.fullR; Recipe I (cut (m.eval z) r)
  | proj {f : D.R} (h : letI := D.field; Op.Good D.n f)
      (hp : letI := D.field; Op.Pure f)
      (hi : letI := D.field; letI := D.idx; Op.mul f f = f) :
      Recipe I (t.act f).range
  | map {f} (h : t.Auto I f) {X} : Recipe I X → Recipe I ((t.act f).map X)
  | inf {X Y} : Recipe I X → Recipe I Y → letI := t.fullR; Recipe I (X ⊓ Y)
  | sup {X Y} : Recipe I X → Recipe I Y → letI := t.fullR; Recipe I (X ⊔ Y)

structure Calibrated [t.Register] : Prop where
  action : m.action = t.motion
  tensor : m.Tensor
  cheap (a r) : letI := t.fullR; t.Cheap (cut (m.dial a) r)
  inv (a r) : letI := t.fullR; t.Sp (cut (m.dial a) r)

end Tape

namespace Arch

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {S : Square D.script}
    (t : Tape S) [t.Register] (m : letI := t.fullR; Meter (F t.Cut))
    (J : letI := D.nf; letI := D.gal; Jets.ArchKit D.arena)
    {s : ℝ} (W : Jets.Workshop D s) {M : Type} (l : Layout u M)

structure Seed (Y : letI := t.fullR; F t.Cut) : Prop where
  source : ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧
    (letI := t.fullR; Y = warp (t.act f) (m.eval z))
  recipe_Y (r : ℝ) : letI := t.fullR; t.Recipe m l.y.bits (cut Y r)
  fresh_Y (r : ℝ) : letI := t.fullR; t.Fresh W.probePort (cut Y r)
  size_Y : letI := t.fullR; size Y ≤ 2
  correlation : letI := t.fullR; 1 ≤ pair (clip Y (-Param.C0) Param.C0) (m.f u l.y.toFun)
  absorb {α : Type} (q : M → α) (hq : Balanced (q ∘ l.mark.toFun)) (a : α → u.Γ) :
    letI := t.fullR
    let H := cadd Y (m.f u (q ∘ l.mark.toFun))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ Param.fog u
  testF (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (x : u.Γ) :
    letI := t.fullR
    dist (warp (t.act (W.testF J l β x)) Y)
      (m.act (l.shift (fun i => β i • x)) Y) ≤ Param.fog u

structure Prepared (N : ℕ) [NeZero N] (Y Z : letI := t.fullR; F t.Cut) : Prop
    extends Seed t m J W l Y where
  recipe_Z : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧
    ∀ r : ℝ, letI := t.fullR; t.Recipe m I (cut Z r)
  fresh_Z (r : ℝ) : letI := t.fullR; t.Fresh W.probePort (cut Z r)
  simple : letI := t.fullR; Simple Z
  cap : letI := t.fullR; InCap (-Param.C0) Param.C0 Z
  close : letI := t.fullR; dist Z (clip Y (-Param.C0) Param.C0) ≤ Param.fog u
  height : letI := t.fullR; spread t.ht Z ≤ s * u.L ^ 4
  testO (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) :
    letI := t.fullR
    let H := cadd Z (W.offset t N)
    dist (warp (t.act (W.testO J l i β)) H) H ≤ 1 / u.P ^ (8 * Param.A)

end Arch

/-- Pillar 6: ArchTheory (existence of prepared archimedean test flags). -/
class ArchTheory [FlagTheory.{1}] : Prop where
  prepare {E : Geo} {u : Param} {D : ActData E u} {S : Square D.script}
    (t : Tape S) [t.Valid] (m : letI := t.fullR; Meter (F t.Cut))
    (J : letI := D.nf; letI := D.gal; Jets.ArchKit D.arena)
    {s : ℝ} (W : Jets.Workshop D s) {M : Type} (l : Layout u M)
    (N : ℕ) [NeZero N] :
    t.Calibrated m → u.P ^ (100 * Param.A) ≤ N →
      ∃ Y Z, Arch.Prepared t m J W l N Y Z

end Conjectures.Bsd.ShaFaithfulV3
