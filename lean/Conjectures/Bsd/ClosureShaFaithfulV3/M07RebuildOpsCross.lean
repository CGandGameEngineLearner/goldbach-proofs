import Conjectures.Bsd.ClosureShaFaithfulV3.M06FSqAndTape

/-!
Pure no-sugar, transparent Rebuild (Pack, Lift, Transfer, RebuildTheory [Pillar 3]),
Ops (Moves, CashLaw, cashExtend, Price, Model, PriceLaw, Site, Transfer, Comparison, Space,
BasicPriceTheory, PriceTheory, OpsTheory [Pillar 4]), and
Cross (Charge, Readout, Dose, Cost, Report, CrossTheory [Pillar 5]).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology Classical MeasureTheory
open scoped BigOperators
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.NSA

instance instFintypeFinEmb {K : Type} [Field K] [NumberField K] {p : Nat.Primes} :
    Fintype (FinEmb K p) :=
  @Fintype.ofFinite _ <| by
    haveI : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
    have hpoly : minpoly ℚ α ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
    let S : Set (Cp p) := (minpoly ℚ α).rootSet (Cp p)
    haveI : Finite S := (Polynomial.rootSet_finite (minpoly ℚ α) (Cp p)).to_subtype
    let toRoot : FinEmb K p → S := fun e => ⟨e α, by
      rw [Polynomial.mem_rootSet_of_ne hpoly]
      have heq_alg : Polynomial.aeval (e α) (minpoly ℚ α) =
          e (Polynomial.aeval α (minpoly ℚ α)) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; exact RingHom.ext fun q => by simp
      rw [heq_alg, minpoly.aeval, map_zero]⟩
    have hinj : Function.Injective toRoot := by
      intro e₁ e₂ he
      have hval : e₁ α = e₂ α := congrArg Subtype.val he
      let E : IntermediateField ℚ K :=
        { carrier := {x | e₁ x = e₂ x}
          algebraMap_mem' := fun q => by simp
          zero_mem' := by simp
          one_mem' := by simp
          mul_mem' := fun ha hb => by change e₁ (_ * _) = e₂ (_ * _); rw [map_mul, map_mul, ha, hb]
          inv_mem' := fun {a} ha => by change e₁ a⁻¹ = e₂ a⁻¹; rw [map_inv₀, map_inv₀, ha], add_mem' := fun ha hb => by change e₁ (_ + _) = e₂ (_ + _); rw [map_add, map_add, ha, hb] }
      have htop : (⊤ : IntermediateField ℚ K) ≤ E :=
        hα ▸ IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hval)
      exact RingHom.ext fun x => htop (by trivial)
    exact Finite.of_injective toRoot hinj

instance instFintypeVPlace {K : Type} [Field K] [NumberField K] {p : Nat.Primes} :
    Fintype (VPlace K p) :=
  @Fintype.ofFinite _ <| by
    haveI : Fact p.val.Prime := ⟨p.property⟩
    exact Finite.of_surjective (VPlace.mk (K := K) (p := p)) Quotient.mk_surjective

/-! ## Bins, Pack, and RebuildTheory (Pillar 3, Rebuild.Theory) -/

namespace FSq

structure Bin {D : Script} [TapeTheory] (S : FSq D) where
  H : S.tape.Hist
  lo : S.tape.Cut
  hi : S.tape.Cut
  a : ℝ
  δ : ℝ
  valid : S.Valid H
  fine_lo : S.Fine lo
  fine_hi : S.Fine hi
  le : lo ≤ hi
  a_nonneg : 0 ≤ a
  δ_nonneg : 0 ≤ δ
  opt_lo : S.tape.Opt H a lo
  opt_hi : S.tape.Opt H (a + δ) hi
  sp : H.On S.tape.Sp
  sp_lo : S.tape.Sp lo
  sp_hi : S.tape.Sp hi

namespace Bin
variable {D : Script} [TapeTheory] {S : FSq D} (b : S.Bin)

structure Respects (e : Gate →* Gate) : Prop where
  inj : Function.Injective e
  stable (g) : b.H.On (S.tape.Stable (letI := D.field; letI := D.idx; Op.gate (e g)))
  stable_lo (g) : S.tape.Stable (letI := D.field; letI := D.idx; Op.gate (e g)) b.lo
  stable_hi (g) : S.tape.Stable (letI := D.field; letI := D.idx; Op.gate (e g)) b.hi

def wt (X : S.tape.Cut) : ℝ :=
  letI := S.tape.fullR
  len X - len b.lo

def mass : ℝ := b.wt b.hi

def score (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  S.tape.deg (B ++ b.H) X - S.tape.deg (B ++ b.H) b.lo + b.a * b.wt X

def count (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) : ℝ :=
  letI := S.W.cFull
  len (S.tape.sec (B ++ b.H) X (b.a + w)) -
    len (S.tape.sec (B ++ b.H) b.lo (b.a + w))

def value (B : S.tape.Hist) (w : ℝ) : ℝ := b.count B b.hi w

def credit (f : Fee D) : ℝ :=
  if h : f.Valid S.menu then S.ordinary ⟨f.slot, h.mem⟩ else 0

structure Good (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Good X

structure Fine (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Fine X

end Bin

end FSq

abbrev packUltra : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

structure Pack (D : Script) [TapeTheory] where
  S : ℕ → FSq D
  J : ℕ → Type
  finite (n : ℕ) : Fintype (J n)
  bin (n : ℕ) (j : J n) : (S n).Bin
  e : Gate →* Gate
  respects (n j) : (bin n j).Respects e
  m : ℝ
  pos : 0 < m
  mass : Tendsto (fun n => letI := finite n; ∑ j, (bin n j).mass) packUltra (𝓝 m)
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in packUltra, ∀ j, (bin n j).δ ≤ ε

namespace Pack
variable {D : Script} [TapeTheory] (P : Pack D)

abbrev I := Σ n, P.J n
abbrev b (i : P.I) := P.bin i.1 i.2
def credits (f : Fee D) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ _j : P.J n, FSq.Bin.credit (S := P.S n) f

structure Fits (M : Menu) : Prop where
  sub (n : ℕ) : M ≤ (P.S n).menu
  bound (s : M.carrier) : ∃ C, ∀ᶠ n in packUltra, Pack.credits P (Fee.ordinary s.val) n ≤ C

abbrev Cuts := ∀ i : P.I, (P.S i.1).tape.Cut
def lo : P.Cuts := fun i => (P.b i).lo
def hi : P.Cuts := fun i => (P.b i).hi
abbrev Hist := History D.K P.Cuts
abbrev run (B : P.Hist) (i : P.I) := B.instCut (fun X => X i)

def wt (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j, (P.bin n j).wt (X ⟨n, j⟩)

def value (B : P.Hist) (w : ℝ) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j, (P.bin n j).value (P.run B ⟨n, j⟩) w

def score (B : P.Hist) (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j, (P.bin n j).score (P.run B ⟨n, j⟩) (X ⟨n, j⟩)

def Good (X : P.Cuts) : Prop := ∀ i, (P.b i).Good (X i)

structure Bounded (X : P.Cuts) : Prop where
  fine (i) : (P.b i).Fine (X i)
  bound : ∃ C, ∀ᶠ n in packUltra, C ≤ P.score [] X n

structure Valid (B : P.Hist) : Prop where
  active :
    letI := D.field; letI := D.numberField
    B.Active
  bounded : B.On P.Bounded

def infCuts (X Y : P.Cuts) : P.Cuts := fun i =>
  letI := (P.S i.1).tape.fullR
  X i ⊓ Y i

def supCuts (X Y : P.Cuts) : P.Cuts := fun i =>
  letI := (P.S i.1).tape.fullR
  X i ⊔ Y i

structure Lift (S : Square D) where
  lift : P.Cuts → S.tape.Cut
  len_lift {X} : P.Good X →
    (letI := S.tape.fullR; Tendsto (P.wt X) packUltra (𝓝 (P.m * len (lift X))))
  lift_lo : lift P.lo = ⊥
  lift_hi : lift P.hi = ⊤
  lift_inf {X Y} : P.Good X → P.Good Y →
    (letI := S.tape.fullR; lift (P.infCuts X Y) = lift X ⊓ lift Y)
  lift_sup {X Y} : P.Good X → P.Good Y →
    (letI := S.tape.fullR; lift (P.supCuts X Y) = lift X ⊔ lift Y)
  lift_gate {X} : P.Good X → ∀ g : Gate,
    lift (fun i => ((P.S i.1).tape.act (letI := D.field; letI := D.idx; Op.gate (P.e g))).map (X i)) =
      (S.tape.act (letI := D.field; letI := D.idx; Op.gate g)).map (lift X)
  sp {X} : P.Good X → (∀ i, (P.S i.1).tape.Sp (X i)) → S.tape.Sp (lift X)
  deg {X} : P.Bounded X → ∀ {B}, P.Valid B →
    ∃ c, Tendsto (P.score B X) packUltra (𝓝 c) ∧
      c ≤ P.m * S.tape.deg (B.instCut lift) (lift X)
  value {B} : P.Valid B → ∀ w,
    (letI := S.W.cFull;
     Tendsto (P.value B w) packUltra (𝓝 (P.m * len (S.tape.sol (B.instCut lift) w))))

structure Transfer (S : FSq D) extends P.Lift S.toSquare where
  fine {X} : P.Bounded X → S.Fine (lift X)
  fee {f : Fee D} : f.Valid S.menu → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in packUltra, P.m * S.fee f ≤ Pack.credits P f n + ε

end Pack

/-- Pillar 3: RebuildTheory (bin reconstruction of folded squares). -/
class RebuildTheory : Prop where
  rebuild {D : Script} [TapeTheory] (P : Pack D) {M : Menu} (h : P.Fits M) :
    ∃ S : FSq D, S.menu = M ∧ Nonempty (P.Transfer S)

/-! ## Grid Moves and Cash Extension (Ops.Moves, Ops.Cash, Ops.Price) -/

namespace LevelsExt

def step {K : Type} [Field K] (g : Levels) {p : Nat.Primes} {L : Type*}
    (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) : Move K L where
  v := ⟨p, v⟩
  d := g.jump i
  nonneg := (g.jump_pos i).le
  X := f v i

def burst {K : Type} [Field K] [NumberField K] (g : Levels) {p : Nat.Primes} {L : Type*}
    (f : VPlace K p → Fin g.n → L) (i : Fin g.n) : History K L :=
  (Finset.univ : Finset (VPlace K p)).toList.map fun v => step g f v i

def rounds {K : Type} [Field K] [NumberField K] (g : Levels) {p : Nat.Primes} {L : Type*}
    (f : VPlace K p → Fin g.n → L) : History K L :=
  (List.ofFn (burst g f)).reverse.flatten

def moves {K : Type} [Field K] [NumberField K] {X : Type*} [Flags X]
    (g : Levels) {p : Nat.Primes} (Q : VPlace K p → X) : History K (Obj X) :=
  rounds g (fun v => g.sample (Q v))

end LevelsExt

namespace Ops

structure CashLaw {X I : Type*} [Flags X] [Fintype I]
    (w : I → ℝ) (D : Set X) (p : (I → X) → X) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  sup_mem : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D
  shift_mem : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D
  mono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y
  cash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
    p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i)
  trace : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)

lemma dense_forall {Y : Type*} [TopologicalSpace Y] {D : Set Y}
    (hd : Dense D) (ι : Type*) : Dense {y : ι → Y | ∀ i, y i ∈ D} := by
  intro y
  have hcl : closure {z : ι → Y | ∀ i, z i ∈ D} = {z | ∀ i, z i ∈ closure D} := by
    simpa [Set.pi] using closure_pi_set (Set.univ : Set ι) (fun _ : ι => D)
  rw [hcl]
  exact fun _ => hd _

def cashExtend {X I : Type*} [Flags X] {D : Set X} (hd : Dense D)
    (p : (I → X) → X) : (I → X) → X :=
  (dense_forall hd I).extend (fun x => p x)

end Ops

/-! ## Folded Square States, Prices, Models, and OpsTheory (Pillar 4) -/

namespace Tape
variable {D : Script} {S : Square D} (t : Tape S)

def price [FlagTheory.{1}] (B : t.Hist) :
    letI := t.fullR; F t.Cut :=
  letI := t.fullR
  assemble (F t.Cut) fun s => t.hn B (-s)

end Tape

namespace FSq

variable {D : Script} [TapeTheory] (S : FSq D)

lemma stable_states (g : Gate) {X : S.tape.Cut} (h : X ∈ S.states) :
    S.tape.motion g X ∈ S.states := by
  letI := S.tape.fullR
  exact CompleteSublattice.Family.mem_sInf.mpr fun L hL =>
    hL.2 g (CompleteSublattice.Family.mem_sInf.mp h L hL)

def motion : letI := S.tape.fullR; GateAction S.states :=
  letI := S.tape.fullR
  { toFun := fun g =>
      { toOrderIso :=
          { toFun := fun X => ⟨S.tape.motion g X.1, S.stable_states g X.2⟩
            invFun := fun X => ⟨S.tape.motion g⁻¹ X.1, S.stable_states g⁻¹ X.2⟩
            left_inv := fun X => Subtype.ext (by
              have hinv : S.tape.motion g⁻¹ * S.tape.motion g = 1 :=
                (S.tape.motion.map_mul g⁻¹ g).symm.trans
                  ((congrArg S.tape.motion (show g⁻¹ * g = 1 from
                    Gate.ext (Equiv.ext fun x => g.perm.apply_symm_apply x))).trans S.tape.motion.map_one)
              exact congrArg (fun e : RIso S.tape.Cut S.tape.Cut => e X.1) hinv)
            right_inv := fun X => Subtype.ext (by
              have hinv : S.tape.motion g * S.tape.motion g⁻¹ = 1 :=
                (S.tape.motion.map_mul g g⁻¹).symm.trans
                  ((congrArg S.tape.motion (show g * g⁻¹ = 1 from
                    Gate.ext (Equiv.ext fun x => g.perm.symm_apply_apply x))).trans S.tape.motion.map_one)
              exact congrArg (fun e : RIso S.tape.Cut S.tape.Cut => e X.1) hinv)
            map_rel_iff' := by
              intro X Y
              exact (S.tape.motion g).toOrderIso.map_rel_iff' }
        len_eq := fun X => (S.tape.motion g).len_eq X.1 }
    map_one' := RIso.ext fun X =>
      Subtype.ext (congrArg (fun e : RIso S.tape.Cut S.tape.Cut => e X.1) S.tape.motion.map_one)
    map_mul' := fun g h => RIso.ext fun X =>
      Subtype.ext (congrArg (fun e : RIso S.tape.Cut S.tape.Cut => e X.1) (S.tape.motion.map_mul g h)) }

def realize (s : S.menu.carrier) (X : S.states) : (S.slot s).obj.Cut :=
  S.view s X.1

def Cheap (X : S.states) : Prop := S.tape.Cheap X.1

def cheapLattice : CompleteSublattice S.states :=
  letI := S.tape.fullR
  sInf {L | (∀ ⦃X : S.states⦄, S.Cheap X → X ∈ L) ∧
    (∀ g ⦃X : S.states⦄, X ∈ L → S.motion g X ∈ L)}

structure Stored (B : S.tape.Hist) : Prop where
  active : letI := D.field; letI := D.numberField; B.Active
  on_states : B.On (· ∈ S.states)

variable [FlagTheory.{1}]

abbrev State :=
  letI := S.tape.fullR
  F S.states

def rawFlag (x : S.State) :
    letI := S.tape.fullR; F S.tape.Cut :=
  letI := S.tape.fullR
  push (Subtype.val : S.states → S.tape.Cut) x

def quoteFlag (B : S.tape.Hist) : S.State :=
  letI := S.tape.fullR
  if S.Stored B then
    Classical.epsilon fun y : S.State => ∀ t : ℝ, (cut y t).val = S.tape.hn B (-t)
  else 0

def charges {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → S.State) : S.tape.Hist :=
  letI := D.field; letI := D.numberField; letI := S.tape.fullR
  (LevelsExt.moves g Q).instCut (Subtype.val : S.states → S.tape.Cut)

def gridPrice {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → S.State) : S.State :=
  letI := S.tape.fullR
  shift (S.quoteFlag (S.charges g Q)) g.hi

def simplePrice {p : Nat.Primes} (Q : VPlace D.K p → S.State) : S.State :=
  letI := S.tape.fullR
  if h : ∃ g : Levels, ∀ v, g.Supports (Q v) then
    S.gridPrice h.choose Q
  else 0

def price {p : Nat.Primes} :
    letI := D.field; letI := D.numberField
    (VPlace D.K p → S.State) → S.State :=
  letI := D.field; letI := D.numberField; letI := S.tape.fullR
  Ops.cashExtend (dense_simple : Dense {x : S.State | Simple x}) (S.simplePrice (p := p))

end FSq

structure Model (D : Script) [TapeTheory] [FlagTheory.{1}] extends FSq D where
  meter : Meter toFSq.State
  action : meter.action = toFSq.motion
  cheap_dial (a t) :
    letI := toFSq.tape.fullR
    toFSq.Cheap (cut (meter.dial a) t)

abbrev Requested (D : Script) [TapeTheory] [FlagTheory.{1}] (M : Menu) :=
  {S : Model D // M ≤ S.menu}

namespace Ops

structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) :
    price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) :
    price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

structure Site [FlagTheory.{1}] {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  rankLat : RankLat L
  total_one : letI := rankLat; total L = 1
  meter : letI := rankLat; Meter (F L)
  price : letI := rankLat; (V → F L) → F L
  aux : letI := rankLat; F L → F L
  law : letI := rankLat; PriceLaw w meter price
  price_inc {I J : Set ℕ} : Disjoint I J → ∀ (c d : V → Chamber),
    (∀ v, (c v).On I) → (∀ v, (d v).On J) →
    letI := rankLat
    size (price (meter.eval ∘ c)) ^ 2 ≤
      pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))
  aux_act : letI := rankLat; ∀ x (g : Gate), aux (meter.act g x) = meter.act g (aux x)
  aux_size : letI := rankLat; ∀ x, size (aux x) ≤ size x
  aux_asymptote : letI := rankLat; ∀ x, Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)

namespace Site
variable [FlagTheory.{1}] {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B)

abbrev X :=
  letI := s.rankLat
  F s.L

def atom (c : V → Chamber) : s.X :=
  letI := s.rankLat
  s.price (s.meter.eval ∘ c)

inductive Term (I : Set ℕ) : s.X → Prop
  | zero : letI := s.rankLat; Term I 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On I) : Term I (s.atom c)
  | shift {x} : Term I x → (a : ℝ) → letI := s.rankLat; Term I (shift x a)
  | dil {x} : Term I x → (a : ℝ) → letI := s.rankLat; Term I (dil a x)
  | sup {x y} : Term I x → Term I y → letI := s.rankLat; Term I (x ⊔ y)
  | inf {x y} : Term I x → Term I y → letI := s.rankLat; Term I (x ⊓ y)

def leaf (x : V → s.X) (q : ℚ) : s.X :=
  letI := s.rankLat
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

end Site

structure Transfer [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun n => letI := (s n).rankLat; 0) (letI := t.rankLat; 0)
  shift {X x} : Rel X x → ∀ a,
    Rel (fun n => letI := (s n).rankLat; shift (X n) a) (letI := t.rankLat; shift x a)
  dil {X x} : Rel X x → ∀ a,
    Rel (fun n => letI := (s n).rankLat; dil a (X n)) (letI := t.rankLat; dil a x)
  sup {X x Y y} : Rel X x → Rel Y y →
    Rel (fun n => letI := (s n).rankLat; X n ⊔ Y n) (letI := t.rankLat; x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y →
    Rel (fun n => letI := (s n).rankLat; X n ⊓ Y n) (letI := t.rankLat; x ⊓ y)
  trace {X x} : Rel X x →
    Tendsto (fun n => letI := (s n).rankLat; len (X n)) u (𝓝 (letI := t.rankLat; len x))
  size_limit {X x} : Rel X x →
    Tendsto (fun n => letI := (s n).rankLat; size (X n)) u (𝓝 (letI := t.rankLat; size x))

structure Comparison [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Site w B) (t : Bool → Site w B) (l : s.X) (H : s.L) where
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  budget (b) : ∑ i, wt i * (t i).budget b ≤ s.budget b
  g (i : Bool) : s.X → (t i).X
  mono (i) : letI := s.rankLat; letI := (t i).rankLat; Monotone (g i)
  zero (i) : g i (letI := s.rankLat; 0) = (letI := (t i).rankLat; 0)
  g_shift (i) (x) (a) :
    g i (letI := s.rankLat; shift x a) = (letI := (t i).rankLat; shift (g i x) a)
  g_dil (i) (x) (a) :
    g i (letI := s.rankLat; dil a x) = (letI := (t i).rankLat; dil a (g i x))
  g_len (x) : ∑ i, wt i * (letI := (t i).rankLat; len (g i x)) = (letI := s.rankLat; len x)
  g_size (x) :
    ∑ i, wt i * (letI := (t i).rankLat; size (g i x)) ^ 2 = (letI := s.rankLat; size x) ^ 2
  conditional (x) :
    letI := s.rankLat; letI := (t true).rankLat
    pair (indic H) x = len H * len (g true x)
  upper (x) (c : V → Chamber) :
    letI := s.rankLat
    pair l x ≤ size l * √(∑ i, wt i * (letI := (t i).rankLat; dist (g i x) ((t i).atom c)) ^ 2)

structure Space.{uI} [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {I : Type uI} (s : I → Site w B) : Prop where
  compact : ∀ (a : ℕ → I) (u : Ultrafilter ℕ),
    ∃ t : Site w B, (∃ i : I, t.budget ≤ (s i).budget) ∧ Nonempty (Transfer u (fun n => s (a n)) t)
  twist : ∀ (i : I) (l : (s i).X), (∃ I : Set ℕ, (s i).Term I l) →
    ∀ (t : ℝ), ∃ j : Bool → I, Nonempty (Comparison (s i) (fun b => s (j b)) l (letI := (s i).rankLat; cut l t))

end Ops

namespace FSq

structure Pricing {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FSq D) (p : Nat.Primes) : Prop where
  grid {g : Levels} {Q : letI := D.field; letI := D.numberField; VPlace D.K p → S.State} :
    (letI := D.field; letI := D.numberField; letI := S.tape.fullR; ∀ v, g.Supports (Q v)) →
    (letI := D.field; letI := D.numberField; S.price (p := p) Q = S.gridPrice g Q)
  gain {g : Levels} {Q : letI := D.field; letI := D.numberField; VPlace D.K p → S.State} :
    (letI := D.field; letI := D.numberField; letI := S.tape.fullR; ∀ v, g.Supports (Q v)) →
    ∀ (B : S.tape.Hist) (X : S.states),
    (letI := D.field; letI := D.numberField; letI := S.tape.fullR;
     S.tape.deg B X.1 + ∑ v : VPlace D.K p, v.weight * pair (Q v) (indic X) ≤
       S.tape.deg (S.charges g Q ++ B) X.1 + g.hi * len X)
  law :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    Ops.CashLaw VPlace.weight Set.univ (S.price (p := p))
  lip :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    ∀ x y, dist (S.price (p := p) x) (S.price (p := p) y) ≤
      ∑ v : VPlace D.K p, v.weight * dist (x v) (y v)
  act :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    ∀ (Q : VPlace D.K p → S.State) (k : Gate),
    S.price (p := p) (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (S.price (p := p) Q)
  zero :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    S.price (p := p) 0 = 0

end FSq

class BasicPriceTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  has {D : Script} (S : FSq D) {p : Nat.Primes} :
    (letI := D.field; letI := D.numberField; Unram D.K p) → S.Pricing p

class PriceTheory [TapeTheory] [FlagTheory.{1}] : Prop extends BasicPriceTheory where
  sum_weight {K : Type} [Field K] [NumberField K] {p : Nat.Primes} :
    Unram K p → ∑ v : VPlace K p, v.weight = 1
  fee_nonneg {D : Script} (C : Cabinet D) (f : Fee D) : 0 ≤ C.fee f
  cheap_eval {D : Script} (S : Model D) (z : Chamber) :
    letI := S.tape.fullR; Lives S.cheapLattice (S.meter.eval z)
  diag {D : Script} (S : FSq D) {p : Nat.Primes} :
    (letI := D.field; letI := D.numberField; Unram D.K p) →
    ∀ {x : S.State}, (letI := S.tape.fullR; Lives S.cheapLattice x) →
    (letI := D.field; letI := D.numberField; S.price (p := p) (fun _ => x) = x)
  size_const_le {D : Script} (S : FSq D) {p : Nat.Primes} :
    (letI := D.field; letI := D.numberField; Unram D.K p) →
    ∀ x : S.State,
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    size (S.price (p := p) (fun _ => x)) ≤ size x
  asymptote {D : Script} (S : FSq D) {p : Nat.Primes} :
    (letI := D.field; letI := D.numberField; Unram D.K p) →
    ∀ x : S.State,
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    Tendsto (fun t : ℝ => dil t⁻¹ (S.price (p := p) (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : Model D) {p : Nat.Primes} :
    (letI := D.field; letI := D.numberField; Unram D.K p) →
    ∀ {I J : Set ℕ}, Disjoint I J → ∀ (c d : letI := D.field; letI := D.numberField; VPlace D.K p → Chamber),
    (letI := D.field; letI := D.numberField; ∀ v, (c v).On I) →
    (letI := D.field; letI := D.numberField; ∀ v, (d v).On J) →
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    size (S.price (p := p) (S.meter.eval ∘ c)) ^ 2 ≤
      pair (S.price (p := p) (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (S.price (p := p) (S.meter.eval ∘ c))

def Model.budget {D : Script} [TapeTheory] [FlagTheory.{1}]
    (S : Model D) (M : Menu) (b : Fee D) : ℝ :=
  if b.Valid M then S.fee b else 0

def Model.site {D : Script} [TapeTheory] [FlagTheory.{1}] [PriceTheory]
    (S : Model D) {p : Nat.Primes}
    (hp : letI := D.field; letI := D.numberField; Unram D.K p)
    (M : Menu) :
    letI := D.field; letI := D.numberField
    Ops.Site (V := VPlace D.K p) VPlace.weight (Fee D) :=
  letI := D.field; letI := D.numberField; letI := S.tape.fullR
  let hv : S.tape.Valid := (TapeTheory.exists_valid S.toSquare).choose_spec
  let hpr := BasicPriceTheory.has S.toFSq hp
  let hq := D.otherPrime p
  let hqu : Unram D.K hq := (D.exists_active_ne p).choose_spec.1
  let hqpr := BasicPriceTheory.has S.toFSq hqu
  { w_pos := VPlace.weight_pos
    w_sum := PriceTheory.sum_weight hp
    budget := S.budget M
    budget_nonneg := fun b => by
      dsimp only [Model.budget]
      split_ifs
      · exact PriceTheory.fee_nonneg S.toCabinet b
      · exact le_rfl
    L := S.states
    rankLat := inferInstance
    total_one := hv.total_cut
    meter := S.meter
    price := S.price (p := p)
    aux := fun x => S.price (p := hq) (fun _ => x)
    law :=
      { zero := hpr.zero
        lip := hpr.lip
        mono := fun _ _ h => hpr.law.mono (fun _ => trivial) (fun _ => trivial) h
        cash := fun x r => hpr.law.cash (fun _ => trivial) r
        trace := fun x => hpr.law.trace (fun _ => trivial)
        act := fun Q g => by
          change S.price (p := p) (fun v => gateAct S.meter.action g (Q v)) =
            gateAct S.meter.action g (S.price (p := p) Q)
          rw [S.action]
          exact hpr.act Q g
        diag := fun z => PriceTheory.diag S.toFSq hp (PriceTheory.cheap_eval S z) }
    price_inc := PriceTheory.inc S hp
    aux_act := fun x g => by
      change S.price (p := hq) (fun _ => gateAct S.meter.action g x) =
        gateAct S.meter.action g (S.price (p := hq) (fun _ => x))
      rw [S.action]
      exact hqpr.act (fun _ => x) g
    aux_size := PriceTheory.size_const_le S.toFSq hqu
    aux_asymptote := PriceTheory.asymptote S.toFSq hqu }

/-- Pillar 4: OpsTheory (compactness and twisting of operations sites over requested models). -/
class OpsTheory [TapeTheory] [FlagTheory.{1}] : Prop extends PriceTheory where
  space {D : Script} {p : Nat.Primes}
    (hp : letI := D.field; letI := D.numberField; Unram D.K p)
    {M : Menu} (hc : Countable M.carrier) :
    letI := D.field; letI := D.numberField
    Ops.Space (fun w : Requested D M => w.val.site hp M)

/-! ## Charging, Vertical Readout, Dose, and CrossTheory (Pillar 5) -/

namespace Square
variable {D : Script} [TapeTheory] (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) (B : S.tape.Hist) (s : S.menu.carrier)

def guard (m : Move D.K S.tape.Cut) (u : FinPlace D.K) : (S.slot s).obj.Cut :=
  letI := S.W.cFull
  view s m.X ⊔ ((S.slot s).pr {σ | D.here u σ ≠ m.v}).range

def adjust (u : FinPlace D.K) (L : ((S.slot s).loc u).Lat) : ((S.slot s).loc u).Lat :=
  B.foldr (fun m M => if u.1 = m.v.1
    then ((S.slot s).red u (S.guard view s m u)).part M (Tower.Lat.down ((S.slot s).loc u) M m.d)
    else M) L

def basesWith : ∀ u, ((S.slot s).loc u).Lat :=
  fun u => S.adjust view B s u ((S.slot s).base u)

def chargedWith (w : ℝ) : WC.Bundle S.W :=
  ((S.slot s).can w).modify
    (fun u => ((S.slot s).can_loc w u).symm ▸ S.basesWith view B s u)
    (by
      have hfin : ∀ᶠ u : FinPlace D.K in cofinite, ∀ L, S.adjust view B s u L = L := by
        induction B with
        | nil => exact Eventually.of_forall fun _ _ => rfl
        | cons m B ih =>
          have hne : ∀ᶠ u : FinPlace D.K in cofinite, u.1 ≠ m.v.1 := by
            letI := D.field; letI := D.numberField
            have hfin_set : ({u : FinPlace D.K | u.1 = m.v.1} : Set (FinPlace D.K)).Finite := by
              letI := D.field; letI := D.numberField
              refine Set.Finite.subset
                (Set.Finite.image (fun e : FinEmb D.K m.v.1 => (⟨m.v.1, e⟩ : FinPlace D.K)) (Set.toFinite Set.univ)) ?_
              rintro ⟨q, e⟩ hq
              change q = m.v.1 at hq
              subst hq
              exact ⟨e, Set.mem_univ _, rfl⟩
            exact hfin_set.compl_mem_cofinite
          filter_upwards [hne, ih] with u hu he L
          change (if u.1 = m.v.1 then _ else S.adjust view B s u L) = L
          rw [if_neg hu, he L]
      filter_upwards [hfin] with u hu
      show ((S.slot s).can_loc w u).symm ▸ S.adjust view B s u ((S.slot s).base u) =
        ((S.slot s).can w).base u
      rw [hu, (S.slot s).can_base w u])

end Square

namespace FSq

variable {D : Script} [TapeTheory] (S : FSq D)

abbrev charged := S.toSquare.chargedWith S.view

def readout (q : Nat.Primes) (d : ℝ) (X : S.states) : (S.V d).obj.Cut :=
  S.tape.read q d X.1

variable [FlagTheory.{1}]

structure Dose (S : FSq D) (p : Nat.Primes) where
  active : letI := D.field; letI := D.numberField; Unram D.K p
  g : Levels
  Q : letI := D.field; letI := D.numberField; VPlace D.K p → S.State
  supports :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    ∀ v, g.Supports (Q v)
  hi : g.hi = 0
  cheap :
    letI := D.field; letI := D.numberField; letI := S.tape.fullR
    ∀ v, Lives S.cheapLattice (Q v)

namespace Dose
variable {S : FSq D} {p : Nat.Primes} (R : S.Dose p)

def hist : S.tape.Hist := S.charges R.g R.Q

def price : S.State :=
  letI := D.field; letI := D.numberField
  S.price R.Q

def quoteOn (s : S.menu.carrier) :
    letI := S.W.cFull; F (S.slot s).obj.Cut :=
  letI := S.tape.fullR; letI := S.W.cFull
  push (S.realize s) R.price

def can (s : S.menu.carrier) (w : ℝ) : WC.Bundle S.W := S.charged R.hist s w

def bar (s : S.menu.carrier) (u : letI := D.field; FinEmb D.K p) (P : ℝ) :=
  (R.can s s.val.width).trace ⟨p, u⟩ P

def cost (s : S.menu.carrier) (M : (S.slot s).obj.Cut) : ℝ :=
  letI := S.W.cFull
  ((S.slot s).can s.val.width).mass -
    (R.can s s.val.width).price (((S.slot s).can_obj s.val.width).symm ▸ M) +
    s.val.rate * pair (R.quoteOn s) (indic M)

def Fixed (k : Gate) : Prop :=
  letI := D.field; letI := D.numberField; letI := S.tape.fullR
  ∀ v, gateAct S.motion k (R.Q v) = R.Q v

structure Report (s : S.menu.carrier) (q : Nat.Primes) (d P : ℝ) where
  flag : letI := S.W.cFull; (S.slot s).obj.Cut → F (S.V d).obj.Cut
  penalty : letI := D.field; (S.slot s).obj.Cut → FinEmb D.K p → ℝ
  simple {M} : S.Mask s M → (letI := S.W.cFull; Simple (flag M))
  good {M} : S.Mask s M → ∀ t : ℝ, (letI := S.W.cFull; (S.V d).Good (cut (flag M) t))
  near {M} : S.Mask s M →
    (letI := S.W.cFull; letI := S.tape.fullR;
     dist (flag M) (pushF (S.readout q d) R.price) ≤ Real.sqrt d * (s.val.width + d))
  mean {M} : S.Mask s M →
    (letI := S.W.cFull; letI := S.tape.fullR;
     len (flag M) = d * (len R.price - (s.val.width - len M)))
  signal {M} : S.Mask s M → ∀ {A : S.State},
    (letI := S.tape.fullR; Lives S.cheapLattice A) →
    (letI := S.tape.fullR; len A = 0) →
    (letI := D.field; letI := D.numberField; letI := S.W.cFull; letI := S.tape.fullR;
     d * ((∑ v : VPlace D.K p, v.weight * pair (R.Q v) A) +
          pair (indic M) (pushF (S.realize s) A)) ≤
       pair (flag M) (pushF (S.readout q d) A))
  nonneg {M} : S.Mask s M → ∀ u, 0 ≤ penalty M u
  budget {M} : S.Mask s M →
    (letI := D.field; letI := S.W.cFull;
     (∫ t : ℝ, -(S.V d).price (cut (flag M) t)) / d +
       (∑ u : FinEmb D.K p, penalty M u) / (2 * D.g) ≤
       R.cost s M + s.val.nu * d)
  comparison {M N} : S.Mask s M → S.Mask s N →
    ∀ {k : Gate}, R.Fixed k → ∀ u : (letI := D.field; FinEmb D.K p),
      (letI := D.field; letI := S.W.cFull; letI := S.W.hFull ⟨p, u⟩
       (∫ t : ℝ, dist ((S.V d).trace ⟨p, u⟩ P (S.tape.sendMotion d k (cut (flag M) t)))
                      ((S.V d).trace ⟨p, u⟩ P (cut (flag N) t))) ≤
         d * (dist (R.bar s u P (((S.slot s).can_obj s.val.width).symm ▸ ((S.slot s).vert (letI := D.idx; Op.gate k)).map M))
                   (R.bar s u P (((S.slot s).can_obj s.val.width).symm ▸ N)) + penalty M u + penalty N u))

end Dose
end FSq

/-- Pillar 5: CrossTheory (single-digit crossing report for any dose). -/
class CrossTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  report {D : Script} {S : FSq D} {p : Nat.Primes} (R : S.Dose p) (s : S.menu.carrier)
      {q : Nat.Primes} (hne : q ≠ p) {d P : ℝ} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P)

end Conjectures.Bsd.ShaFaithfulV3
