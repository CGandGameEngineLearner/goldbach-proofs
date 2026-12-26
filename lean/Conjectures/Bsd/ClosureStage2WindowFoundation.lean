import Mathlib.NumberTheory.Multiplicity
import Conjectures.Bsd.ClosureStage2WindowFoundation.Quadratic
import Conjectures.Bsd.ClosureStage2WindowFoundation.Live

/- SPDX-License-Identifier: Apache-2.0
   Stage 2 U. See also PC1-W29 Stage2Local and Stage2Pictures, C11 and
   C12 receipts and the C13 cofinite decomposition. The three tests
   concern only normalized pictures over the environment's own good primes.
   No global budget, family of games or choice of tracks is a premise. -/
noncomputable section
namespace Conjectures.Bsd.WindowU

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.W29
open Filter Real Classical MeasureTheory

variable {I E : Type} [Fintype I] [Fintype E] {A : Set Nat.Primes}
  {θ : Nat.Primes → ℝ} {ρ : ℝ}

theorem balance_mono (L : Layout I E) (G : Gear ρ) (R : Tracks A θ)
    {k k' : ℝ} (hk : k ≤ k') (h : Balance L G R clear k) : Balance L G R clear k' := by
  have hw := (UpperAbLedgerClutchBudget.1 L.d).2.1.1
  have hw0 : 0 ≤ wind L.d := by linarith only [hw]
  have hb : 0 ≤ layoutBlemish L := Finset.sum_nonneg fun _ _ => blemish_ge _
  have hp : 0 ≤ purchases L := by
    refine Finset.sum_nonneg fun i _ => ?_
    let q := L.slot i
    have hn : 0 < (L.d.N:ℝ) := zero_lt_one.trans_le L.d.casts
    have hl := q.pos
    have ht : 0 ≤ q.taxLog L.d := by
      apply log_nonneg
      apply (one_le_div (mul_pos L.d.jitter hl)).mpr
      linarith only [mul_le_mul L.d.small q.short hl.le (by norm_num), L.d.casts]
    rw [purchase]
    have hd : 0 ≤ q.diag L.d := mul_nonneg (mul_nonneg hl.le (sq_nonneg _)) ht
    exact add_nonneg (mul_nonneg (by positivity) hd) (linear_ge _ _)
  rw [balance_iff] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right hk hb, mul_le_mul_of_nonneg_right hk hp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (error_ge L θ)) hw0]

def cap (X : ℝ) : ℝ := X / 10^24

/-- Exactly Affordable at the largest allowed k, in scalar form. The bank
    contributes one full blemish and the sum of the runs another quarter. -/
def Price (P : Picture I A) (R : Tracks A θ) (c : ℝ) : Prop :=
  let L := P.plan
  let k := cap P.S.X
  ∃ (r : ℝ) (G : Gear r), 0 < r ∧ G.charge + G.g ≤ k ∧
    (P.d.rank = true → G.charge - 4*G.g ≤ -2*c) ∧
    wind L.d * (L.reward R clear - L.cover - k * layoutError L θ) +
      recipeEdge L.d G * L.mass ≤
        entries L G + G.charge * sweep L.d + 5/4 * k * layoutBlemish L + 2*k*purchases L

theorem price_iff (P : Picture I A) (R : Tracks A θ) (c : ℝ) :
    Price P R c ↔ Affordable P R c := by
  constructor
  · rintro ⟨r,G,hr,hk,hg,h⟩
    exact ⟨r,G,cap P.S.X,hr,hk,le_rfl,hg,(balance_iff _ G R _).mpr h⟩
  · rintro ⟨r,G,k,hr,hg,hk,hc,h⟩
    exact ⟨r,G,hr,hg,hc,(balance_iff _ G R _).mp (balance_mono _ G R hk h)⟩

def index (e : SeedEc.Env) (rank : Bool) : ℝ := if rank then cut e else 0

/-- One R for every matching picture. Only multi-cell pictures with an
    actual edge need an estimate from the public tasks. -/
def Offer (e : SeedEc.Env) (S : Scene) (r : Bool) (U : ℝ) (v : Return) : Prop :=
  ∃ R : Tracks (support e) e.θ,
    ∀ {J : Type} [Fintype J] [Nontrivial J] (P : Picture J (support e)),
      Fits P S (recipe S r) U v → Nonempty P.Edges → Price P R (index e r)

/-- Ordinary short test. Valid permits both signs. -/
def U1 : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
      ∀ v : Return, Valid e S (recipe S false) S.X v → Offer e S false S.X v

/-- Hot non-rank test. At large X the positive sign follows from accuracy. -/
def U2 : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
      ∀ hx : 0 < S.X, S.P = Palette.hot hx →
        ∀ v : Return, Valid e S (recipe S false) (S.X^27) v → v.ζ = 1 →
          Offer e S false (S.X^27) v

/-- Hot rank test. Price uses the same t for all returns and all pictures. -/
def U3 : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
      ∀ hx : 0 < S.X, S.P = Palette.hot hx →
        ∀ v : Return, Valid e S (recipe S true) (S.X^27) v → v.ζ = 1 →
          Offer e S true (S.X^27) v

def Large (e : SeedEc.Env) (X : ℝ) : Prop :=
  256 ≤ X ∧ 10^13 * cut e ≤ X ∧
    ∃ G : Gear (e.r : ℝ), G.charge - 4*G.g = -2*cut e ∧ G.charge + G.g ≤ cap X

theorem large (e : SeedEc.Env) : ∀ᶠ X : ℝ in atTop, Large e X := by
  obtain ⟨G,hg⟩ := tuned e
  filter_upwards [eventually_ge_atTop 256,eventually_ge_atTop (10^13 * cut e),
    eventually_ge_atTop (10^24 * (G.charge + G.g))] with X hx hc hG
  exact ⟨hx,hc,G,hg,by unfold cap; linarith only [hG]⟩

theorem rounds (S : Scene) (hx : 256 ≤ S.X) :
    ((recipe S true).N:ℝ) ≤ S.X ^ 27 := by
  change (⌈S.X ^ 12⌉₊ : ℝ) ≤ _
  calc
    _ ≤ S.X ^ 12 + 1 := (Nat.ceil_lt_add_one (pow_nonneg (by linarith only [hx]) 12)).le
    _ ≤ S.X ^ 12 * 2 := by linarith only [one_le_pow₀ (n := 12) S.big]
    _ ≤ S.X ^ 12 * S.X := mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = S.X ^ 13 := by ring
    _ ≤ _ := pow_le_pow_right₀ S.big (by decide)

/-- A sufficient angular inequality for each of the three tasks. -/
def Energy (P : Picture I A) (R : Tracks A θ) (c : ℝ) : Prop :=
  if P.d.rank then tilted P R c ≤ allowance P / 2 else crossSum P R ≤ allowance P

theorem price_of_energy {e : SeedEc.Env} {S : Scene} {r : Bool} {U : ℝ} {v : Return}
    (hx : Large e S.X) (hu : r = true → U = S.X^27) (P : Picture I (support e))
    (R : Tracks (support e) e.θ) (hf : Fits P S (recipe S r) U v)
    (he : Energy P R (index e r)) : Price P R (index e r) := by
  obtain ⟨hX,ht,G,hg,hcost⟩ := hx
  have hr : (0 : ℝ) < e.r := Nat.cast_pos.mpr e.r_pos
  have hrank : P.d.rank = r := congrArg Recipe.rank hf.book
  have hpay (h : P.d.rank = true) : G.charge - 4*G.g = -2*index e r := by
    rw [index,ite_eq_left (hrank.symm.trans h)]
    exact hg
  apply (price_iff P R _).mpr
  refine ⟨e.r,G,cap P.S.X,hr,by rw [hf.scene]; exact hcost,le_rfl,
    fun h => (hpay h).le,paid_balance P G R hr hf.norm ?_ ?_ hpay ?_⟩
  · intro h
    have h' := hrank.symm.trans h
    rw [hf.book,hf.span,hu h',h']
    exact rounds S hX
  · intro h
    simp [index,hrank.symm.trans h]
  · unfold Energy at he
    split at he
    next h =>
      have hM : P.M = 20 := by rw [hf.norm, Scene.target, ite_eq_left h]
      exact rank_of_tilted P R hM (by
        rw [hf.scene,index,ite_eq_left (hrank.symm.trans h)]; exact ht) he
    next h =>
      have h' : r ≠ true := fun heq => h (hrank.trans heq)
      simpa only [index,ite_eq_right h',mul_zero,add_zero] using he

theorem tiny_energy [Subsingleton I] (P : Picture I A) (R : Tracks A θ) (c : ℝ) :
    Energy P R c := by
  have hx := zero_lt_one.trans_le P.S.big
  have h : 0 ≤ allowance P := div_nonneg (mul_nonneg (by positivity) P.Q_nonneg) (by norm_num)
  have vanish (f : I → I → ℝ) : (∑ i, ∑ j, if i = j then 0 else f i j) = 0 := by
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_left (Subsingleton.elim i j)
  have h₁ : crossSum P R = 0 := by rw [crossSum, vanish (P.pair R clear), zero_div]
  have h₂ : tilted P R c = 0 := by
    rw [tilted, vanish (fun i j => P.pair R clear i j +
      (P.C i).m * (P.C j).m * (width^2 * c)), zero_div]
  unfold Energy
  split
  · rw [h₂]; exact div_nonneg h (by norm_num)
  · rw [h₁]; exact h

theorem mass_ge (q : Strip) : 0 ≤ q.mass := by
  have := q.weight
  exact integral_nonneg fun x => mul_nonneg q.weight.le (exp_pos _).le

theorem strip_lower (q : Strip) (h : ℝ) (hh : -1/2 ≤ h) :
    q.b * q.mass * exp (h*q.x) ≤ q.moment h := by
  rw [mul_right_comm, Strip.mass, ← integral_const_mul, Strip.moment]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
  · unfold Strip.f
    apply Continuous.integrableOn_Ioc
    fun_prop
  · unfold Strip.f Strip.bankAt
    apply Continuous.integrableOn_Ioc
    fun_prop
  intro x hx
  have hp : 0 ≤ q.b * q.f x :=
    mul_nonneg (zero_le_one.trans q.bank_one) (mul_nonneg q.weight.le (exp_pos _).le)
  have he : h*q.x ≤ (x-q.x)/2 + h*x := by
    have ha := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx.1.le)
    linarith only [ha]
  calc
    _ = q.b * q.f x * exp (h*q.x) := by ring
    _ ≤ q.b * q.f x * exp ((x-q.x)/2 + h*x) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hp
    _ = _ := by rw [exp_add, Strip.bankAt]; ring

omit [Fintype E] in
/-- A lower bound on cover that is independent of the number of slots
    and of the distance between their extreme sites. -/
theorem cover_lower (L : Layout I E) {x : ℝ} (hx : 0 ≤ x)
    (hb : ∀ i, x ≤ (L.slot i).b) : (x * L.mass)^2 ≤ 2 * L.cover := by
  let a (i : I × Bool) := x * (L.slot i).mass
  let lo (i : I × Bool) := (L.slot i).moment (-1/2)
  let hi (i : I × Bool) := (L.slot i).moment (1/2)
  have pos (i : I × Bool) : 0 ≤ a i := mul_nonneg hx (mass_ge _)
  have h (i : I × Bool) (y : ℝ) (hy : -1/2 ≤ y) :
      a i * exp (y*(L.slot i).x) ≤ (L.slot i).moment y :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb i) (mass_ge _))
      (exp_pos _).le).trans (strip_lower _ _ hy)
  have lo0 (i : I × Bool) : 0 ≤ lo i :=
    (mul_nonneg (pos i) (exp_pos _).le).trans (h i _ le_rfl)
  have hi0 (i : I × Bool) : 0 ≤ hi i :=
    (mul_nonneg (pos i) (exp_pos _).le).trans (h i (1/2) (by norm_num))
  have one (i j : I × Bool) (ord : (L.slot i).x ≤ (L.slot j).x) :
      a i * a j ≤ lo i * hi j := by
    apply le_trans _ (mul_le_mul (h i (-1/2) le_rfl) (h j (1/2) (by norm_num))
      (mul_nonneg (pos j) (exp_pos _).le) (lo0 i))
    rw [mul_mul_mul_comm (a i), ← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (pos i) (pos j)) (one_le_exp (by linarith only [ord]))
  have both (i j : I × Bool) : a i * a j ≤ lo i * hi j + lo j * hi i := by
    rcases le_total (L.slot i).x (L.slot j).x with h₁|h₂
    · exact (one i j h₁).trans (le_add_of_nonneg_right (mul_nonneg (lo0 j) (hi0 i)))
    · rw [mul_comm (a i)]
      exact (one j i h₂).trans (le_add_of_nonneg_left (mul_nonneg (lo0 i) (hi0 j)))
  have hs : (∑ i, ∑ j, lo i * hi j) = L.cover := by
    rw [Layout.cover, Layout.moment, Layout.moment, Finset.sum_mul_sum]
  have ht : (∑ i, ∑ j, lo j * hi i) = L.cover := by rw [Finset.sum_comm, hs]
  rw [Layout.mass, Finset.mul_sum, sq, Finset.sum_mul_sum]
  apply le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => both i j)
  simp only [Finset.sum_add_distrib, hs, ht, two_mul, le_refl]

/-- The price is paid for every weighting whenever the uncorrected reward
    uses at most half of cover. This in particular handles every empty edge set. -/
theorem half_cover {e : SeedEc.Env} {S : Scene} {r : Bool} {U : ℝ} {v : Return}
    (hx : Large e S.X) (hu : r = true → U = S.X^27) (P : Picture I (support e))
    (R : Tracks (support e) e.θ) (hf : Fits P S (recipe S r) U v)
    (lat : P.plan.reward R clear ≤ P.plan.cover / 2) : Price P R (index e r) := by
  obtain ⟨hX,ht,G,hg,hcost⟩ := hx
  have hr : (0 : ℝ) < e.r := Nat.cast_pos.mpr e.r_pos
  have hpos := zero_lt_one.trans_le P.S.big
  have hw := (UpperAbLedgerClutchBudget.1 P.d).2.1.1
  have hw0 : 0 ≤ wind P.d := by linarith only [hw]
  have hrank : P.d.rank = r := congrArg Recipe.rank hf.book
  have heq (h : P.d.rank = true) : G.charge - 4*G.g = -2*index e r := by
    rw [index,ite_eq_left (hrank.symm.trans h)]
    exact hg
  have hcap : 0 ≤ cap P.S.X := by unfold cap; positivity
  have hp : 0 ≤ purchases P.plan :=
    le_trans (mul_nonneg (by positivity) P.Q_nonneg) (picture_purchases P)
  apply (price_iff P R _).mpr
  refine ⟨e.r,G,cap P.S.X,hr,by rw [hf.scene]; exact hcost,le_rfl,
    fun h => (heq h).le,balance_of_excess P.plan G R hr hcap ?_⟩
  apply le_trans _ (mul_nonneg (mul_nonneg (by norm_num) hcap) hp :
    0 ≤ 2*cap P.S.X*purchases P.plan)
  change wind P.d * (P.plan.reward R clear - P.plan.cover - G.charge) +
    recipeEdge P.d G * P.plan.mass ≤ 0
  unfold recipeEdge
  split
  next h =>
    have h' := hrank.symm.trans h
    have hn : (P.d.N:ℝ) ≤ P.U := by
      rw [hf.book,hf.span,hu h',h']
      exact rounds S hX
    have hb (i : P.StripIdx × Bool) : P.S.X ≤ (P.plan.slot i).b := by
      have hb : P.S.X ≤ bank P.S.X := by
        unfold bank
        linarith only [le_self_pow₀ P.S.big (by decide : (4:ℕ) ≠ 0),hpos]
      exact hb.trans (le_mul_of_one_le_right (bank_nonneg _)
        (one_le_exp (div_nonneg i.1.2.start_mem.1 (by norm_num))))
    have hmass : 2 ≤ P.plan.mass := by
      rw [P.mass,hf.norm,Scene.target,ite_eq_left h,width]
      linarith only [exp_pos (-P.e.gap/2)]
    have hcov := cover_lower P.plan hpos.le hb
    have hmin := pow_le_pow_left₀ (by positivity : 0 ≤ P.S.X * 2)
      (mul_le_mul_of_nonneg_left hmass hpos.le) 2
    have hc : 4*G.g ≤ G.charge + P.plan.cover/2 := by
      rw [← hf.scene] at ht
      linarith only [ht,hcov,hmin,hg,le_self_pow₀ P.S.big (by decide : (2:ℕ) ≠ 0),hpos]
    linarith only [mul_le_mul_of_nonneg_left (mass_rank P hf.norm h hn) G.hg.le,
      mul_le_mul_of_nonneg_left hc hw0,mul_le_mul_of_nonneg_left lat hw0]
  next _ =>
    have hc : 0 ≤ P.plan.cover := by
      rw [P.cover]
      exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one P.z_bound.1)) P.area_nonneg
    rw [zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hw0 (by linarith only [lat,hc,G.charge_nonneg hr])

theorem no_edges {e : SeedEc.Env} {S : Scene} {r : Bool} {U : ℝ} {v : Return}
    (hx : Large e S.X) (hu : r = true → U = S.X^27) (P : Picture I (support e))
    (R : Tracks (support e) e.θ) (hf : Fits P S (recipe S r) U v)
    (he : ¬ Nonempty P.Edges) : Price P R (index e r) := by
  apply half_cover hx hu P R hf
  have hz : P.plan.reward R clear = 0 :=
    Finset.sum_eq_zero fun i _ => False.elim (he ⟨i⟩)
  rw [hz,P.cover]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg zero_le_one P.z_bound.1)) P.area_nonneg) (by norm_num)

theorem local_test {e : SeedEc.Env} {S : Scene} {r : Bool} {U : ℝ}
    (hx : Large e S.X) (hu : r = true → U = S.X^27) :
    LocalAt (support e) e.θ S (recipe S r) U (index e r) ↔
    ∀ v : Return, Valid e S (recipe S r) U v → (r = true → v.ζ = 1) →
      Offer e S r U v := by
  constructor
  · intro h v hv hz
    obtain ⟨R,hR⟩ := h v hv.1 hv.2.1 hv.2.2 hz
    refine ⟨R,?_⟩
    intro J inst nt P f _
    exact (price_iff _ _ _).mpr (hR P f.scene f.book f.span f.echo f.norm)
  · intro h v hp hl ha hz
    obtain ⟨R,hR⟩ := h v ⟨hp,hl,ha⟩ hz
    refine ⟨R,?_⟩
    intro J inst P hS hd hU hv hm
    have hf : Fits P S (recipe S r) U v := ⟨hS,hd,hU,hv,hm⟩
    apply (price_iff P R _).mp
    rcases subsingleton_or_nontrivial J with hJ | hJ
    · exact price_of_energy hx hu P R hf (tiny_energy P R _)
    · by_cases he : Nonempty P.Edges
      · exact hR P hf he
      · exact no_edges hx hu P R hf he

theorem short_local (h : U1) (e : SeedEc.Env) (hu : e.Untwisted) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
      LocalAt (support e) e.θ S (recipe S false) S.X 0 := by
  filter_upwards [large e,h e hu] with X hx hX S hs
  subst X
  exact (local_test (S := S) (r := false) (U := S.X) hx (by simp)).mpr
    fun v hv _ => hX S rfl v hv

theorem hot_local (h : U2) (e : SeedEc.Env) (hu : e.Untwisted) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X → ∀ ha : 0 < S.X, S.P = Palette.hot ha →
      LocalAt (support e) e.θ S (recipe S false) (S.X^27) 0 := by
  filter_upwards [large e,h e hu] with X hx hX S hs ha hP
  subst X
  exact (local_test (S := S) (r := false) (U := S.X^27) hx (by simp)).mpr
    fun v hv _ => hX S rfl ha hP v hv (long_sign S hx.1 v false hv.2.2)

theorem rank_local (h : U3) (e : SeedEc.Env) (hu : e.Untwisted) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X → ∀ ha : 0 < S.X, S.P = Palette.hot ha →
      LocalAt (support e) e.θ S (recipe S true) (S.X^27) (cut e) := by
  filter_upwards [large e,h e hu] with X hx hX S hs ha hP
  subst X
  exact (local_test (S := S) (r := true) (U := S.X^27) hx (fun _ => rfl)).mpr
    fun v hv hz => hX S rfl ha hP v hv (hz rfl)

theorem supply (h₁ : U1) (h₂ : U2) (h₃ : U3) : LocalSupply := by
  intro e hu
  refine ⟨support e,cut e,cofin e,by unfold cut; linarith,?_⟩
  filter_upwards [short_local h₁ e hu, hot_local h₂ e hu, rank_local h₃ e hu] with X a b c S hS
  exact ⟨a S hS, fun hx hp => ⟨b S hS hx hp,c S hS hx hp⟩⟩

theorem endpoints (h₁ : U1) (h₂ : U2) (h₃ : U3) : Core ∧ Full :=
  Stage2Local (supply h₁ h₂ h₃)

/-- Vary the two weights while keeping the sites, angles and actual edges. -/
def reweight (P : Picture Bool A) (m : Bool → ℝ) (hm : ∀ i, 0 < m i) :
    Picture Bool A where
  S := P.S
  t := P.t
  d := P.d
  e := P.e
  U := P.U
  C i := {P.C i with m := m i, pos := hm i}
  jitter_ok := P.jitter_ok
  inside := P.inside
  apart := P.apart
  avoid := P.avoid
  rank := P.rank
  span := P.span
  prime := P.prime

theorem edges_reweight (P : Picture Bool A) (m : Bool → ℝ) (hm : ∀ i, 0 < m i)
    (he : Nonempty P.Edges) : Nonempty (reweight P m hm).Edges := by
  obtain ⟨⟨i,j,h,⟨p,hp⟩,u,w⟩⟩ := he
  have eq : (reweight P m hm).arc i j h = P.arc i j h := by cases h <;> rfl
  exact ⟨⟨i,j,h,⟨p,by rw [eq]; exact hp⟩,u,w⟩⟩

def coeff (P : Picture Bool A) (R : Tracks A θ) (i j : Bool) : ℝ :=
  P.S.P.sortedScore P.S.X R clear P.e.ζ P.e.gap
    (P.C i).x (P.C j).x ((P.C i).σ*(P.C j).σ) P.t ((P.C i).a,(P.C j).a)

theorem allowance_large (P : Picture I A) (hx : 10^14 ≤ P.S.X) :
    P.Q ≤ allowance P / 2 := by
  have hn : P.S.X ≤ (P.d.N:ℝ) * P.S.X^10 :=
    (le_self_pow₀ P.S.big (by decide : (10:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) P.d.casts)
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right (hx.trans hn) P.Q_nonneg,P.Q_nonneg]

/-- With an arbitrary rail already fixed, a positive two-site allocation is
    always available. This serves as a model check, with the reverse quantifier
    order from the required universal estimate on all weights. -/
theorem paid_pair {e : SeedEc.Env} {S : Scene} {r : Bool} {U : ℝ} {v : Return}
    (hX : 10^14 ≤ S.X) (hx : Large e S.X) (hu : r = true → U = S.X^27)
    (P : Picture Bool (support e)) (hf : Fits P S (recipe S r) U v)
    (hedge : Nonempty P.Edges) (R : Tracks (support e) e.θ) :
    ∃ Q : Picture Bool (support e), Fits Q S (recipe S r) U v ∧
      Nonempty Q.Edges ∧ Affordable Q R (index e r) := by
  let c := index e r
  let B := (coeff P R true false + coeff P R false true)/2 + width^2*c
  let b := (P.M/2) / (|B|+1)
  let a := P.M - b
  have hM : 0 < P.M := by rw [hf.norm]; exact zero_lt_one.trans_le (P.S.target_lb _)
  have hb : 0 < b := by unfold b; positivity
  have he : b * (|B|+1) = P.M/2 := div_mul_cancel₀ _ (by positivity)
  have hba : b ≤ P.M/2 := by linarith only [he,mul_nonneg hb.le (abs_nonneg B)]
  have ha : 0 < a := by unfold a; linarith only [hba,hM]
  have hB : b * B ≤ a := by
    unfold a
    linarith only [he,hba,hb,mul_le_mul_of_nonneg_left (le_abs_self B) hb.le]
  let m (i : Bool) := if i then b else a
  have hm (i : Bool) : 0 < m i := by cases i; exact ha; exact hb
  let Q := reweight P m hm
  have hQ : Q.M = P.M := by
    change ∑ i, m i = _
    rw [Fintype.sum_bool]
    change b + a = P.M
    unfold a
    ring
  have hfit : Fits Q S (recipe S r) U v :=
    ⟨hf.scene,hf.book,hf.span,hf.echo,hQ.trans hf.norm⟩
  have hT : tilted Q R c = a*b*B := by
    simp only [tilted,Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    change (0 + (b*a*coeff P R true false + b*a*(width^2*c)) +
      (a*b*coeff P R false true + a*b*(width^2*c) + 0))/2 = _
    unfold B
    ring
  have hh : tilted Q R c ≤ allowance Q / 2 := by
    apply le_trans _ (allowance_large Q (by rw [hfit.scene]; exact hX))
    rw [hT, Picture.Q, Fintype.sum_bool]
    change a*b*B ≤ b^2 + a^2
    linarith only [mul_le_mul_of_nonneg_left hB ha.le, sq_nonneg b]
  refine ⟨Q,hfit,edges_reweight P m hm hedge,(price_iff Q R _).mp
    (price_of_energy hx hu Q R hfit ?_)⟩
  unfold Energy
  split
  · exact hh
  next h =>
    have hz : c = 0 := by
      have h' : Q.d.rank = r := congrArg Recipe.rank hfit.book
      exact ite_eq_right (fun e' => h (h'.trans e'))
    rw [tilted_eq,hz,mul_zero,mul_zero,zero_div,add_zero] at hh
    have hq := allowance_large Q (by rw [hfit.scene]; exact hX)
    linarith only [hh,hq,Q.Q_nonneg]

def PaidAt (e : SeedEc.Env) (S : Scene) (r : Bool) (U ζ : ℝ) : Prop :=
  ∃ v : Return, Valid e S (recipe S r) U v ∧ v.ζ = ζ ∧
    ∀ R : Tracks (support e) e.θ, ∃ Q : Picture Bool (support e),
      Fits Q S (recipe S r) U v ∧ Nonempty Q.Edges ∧ Affordable Q R (index e r)

theorem working_scenes (e : SeedEc.Env) :
    ∀ᶠ X : ℝ in atTop, ∃ S : Scene, S.X = X ∧ (∃ h : 0 < S.X, S.P = Palette.hot h) ∧
      PaidAt e S false S.X 1 ∧ PaidAt e S false S.X (-1) ∧
      PaidAt e S false (S.X^27) 1 ∧ PaidAt e S true (S.X^27) 1 := by
  filter_upwards [live_scenes e,large e,eventually_ge_atTop (10^14)] with X hv hx hX
  obtain ⟨S,hs,hot,a,b,d,f⟩ := hv
  subst X
  have pay (r : Bool) (U ζ : ℝ) (hu : r = true → U = S.X^27) (h : LiveAt e S r U ζ) :
      PaidAt e S r U ζ := by
    obtain ⟨v,valid,sign,P,fit,_,edge⟩ := h
    exact ⟨v,valid,sign,paid_pair hX hx hu P fit edge⟩
  exact ⟨S,rfl,hot,pay false _ _ (by simp) a,pay false _ _ (by simp) b,
    pay false _ _ (by simp) d,pay true _ _ (fun _ => rfl) f⟩

/-- Optional C11 input, using its verified projection. A single gear is
    enough to recover all three public specifications, without any conversion
    between receipt types from the two different namespaces. -/
theorem tasks_of_games
    (g : ∀ e : SeedEc.Env, e.Untwisted → Stage2RecycleA.AirClutch.StadiumSink.ClutchGameSupply e) :
    U1 ∧ U2 ∧ U3 := by
  have all (e : SeedEc.Env) (hu : e.Untwisted) :
      ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
        ∀ r U v, Offer e S r U v := by
    obtain ⟨G,hg⟩ := tuned e
    have H := Stage2RecycleA.UpperAcAirClutchToRankUpper.1 e (g e hu)
    obtain ⟨R,_,_,k,_,_,book⟩ := H.provide G
    filter_upwards [eventually_ge_atTop (10^24 * (G.charge + G.g)),
      eventually_ge_atTop (10^24 * k)] with X hG hk S hS r U v
    refine ⟨R,?_⟩
    intro J inst nt P f _
    obtain ⟨s,cert⟩ := (book P.plan P.legal).1
    apply (price_iff _ _ _).mpr
    refine ⟨e.r,G,k,Nat.cast_pos.mpr e.r_pos,?_,?_,?_,balance_of_cert _ G R clear k s cert⟩
    · rw [f.scene,hS]; linarith only [hG]
    · rw [f.scene,hS]; linarith only [hk]
    · intro h
      rw [f.book] at h
      change r = true at h
      rw [index,ite_eq_left h]
      exact hg.le
  refine ⟨?_,?_,?_⟩
  · intro e hu
    filter_upwards [all e hu] with X h S hS v _
    exact h S hS _ _ _
  · intro e hu
    filter_upwards [all e hu] with X h S hS _ _ v _ _
    exact h S hS _ _ _
  · intro e hu
    filter_upwards [all e hu] with X h S hS _ _ v _ _
    exact h S hS _ _ _

/-- Optional C13 consumer. The full environment is preserved. -/
theorem window_of_provider (f : C13.Provider) : OneWindow := by
  intro e hu
  obtain ⟨A,hA,tests⟩ := (C13.provider_iff_split.mp f).1 e hu
  have hflip : e.flip = clear := by
    funext p
    change decide (¬IsSquare (e.rad : ZMod p.val)) = false
    have hrad : e.rad = 1 := hu
    simp [hrad, IsSquare.one]
  rw [hflip] at tests
  obtain ⟨c,hc,k,hk,h⟩ := tests.long (cut e) (by unfold cut; linarith)
  refine ⟨A,c,hA,by unfold cut at hc; linarith,tests.raw,k,hk,?_⟩
  filter_upwards [h] with X H hx
  exact H (Palette.hot hx) le_rfl (fun a => (radius_mem hx.le a).1) rfl

theorem square_lift (p x y : ℕ) (hxy : y ≤ x) (h : p ∣ x - y) :
    p^2 ∣ x^p - y^p := by
  rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hxy] at h
  rw [← Int.natCast_dvd_natCast, Int.ofNat_sub (Nat.pow_le_pow_left hxy p)]
  simp only [Nat.cast_pow]
  rw [sq, ← geom_sum₂_mul]
  exact mul_dvd_mul (dvd_geom_sum₂_self h) h

end Conjectures.Bsd.WindowU

/-- Reserve carrier only (prime 659). The analytic consumer is WindowU.endpoints. -/
theorem Conjectures.Bsd.ClosureStage2WindowFoundation :
    (∀ (n : ℕ), 659 ∣ n ^ 659 - n) := by
  intro n
  have hp : Nat.Prime 659 := by norm_num
  have : Fact (Nat.Prime 659) := ⟨hp⟩
  have hle : n ≤ n ^ 659 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 659 - n : ℕ) : ZMod 659) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 659 - n) 659).mp hcast

end
