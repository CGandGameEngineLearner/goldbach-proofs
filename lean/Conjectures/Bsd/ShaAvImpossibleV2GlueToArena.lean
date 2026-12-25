import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV2

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter

section
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvCoarseV1

private theorem payloadOfValue (I : NSA.Obj.{0}) (d : G GermKit.D.{0})
    (h : tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private theorem goodZeroOp (D : Script) : Op.Good D.n (0 : D.R) := by
  classical
  let ps := obj_single_tok D.S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : D.S.token = g s α := ps.choose_spec.choose_spec
  have hM : (opObj D.S D.K Gate).token =
      g s (fun k => Matrix (α k) (α k) (MonoidAlgebra D.K Gate)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]
    rfl
  let pm := exists_pay ((tok_payload (0 : D.R)).trans hM)
  let r := pm.choose
  let a := pm.choose_spec.choose
  have hp : payload (0 : D.R) =
      G.map (fun β : Type =>
        (⟨Matrix β β (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) D.S.token := by
    exact payloadOfValue (opObj D.S D.K Gate) _ _
  have hz : ∀ᶠ k in base r.stage, a k = 0 := by
    apply pay_eq.mp
    calc
      pay r.stage a = payload (0 : D.R) := pm.choose_spec.choose_spec
      _ = pay s (fun k => (0 : Matrix (α k) (α k) (MonoidAlgebra D.K Gate))) := by
        rw [hp, hS]
        rfl
      _ = _ := (pay_reidx r (fun k =>
        (0 : Matrix (α k) (α k) (MonoidAlgebra D.K Gate)))).symm
  have hh : Op.logHouse (0 : D.R) = 0 := by
    change germ r.stage (fun k => sInf {c : ℝ | 0 ≤ c ∧
      ∀ i j b (v : Arch D.K), ‖v ((a k i j).coeff b)‖ ≤ Real.exp c}) = std (0 : ℝ)
    rw [← germ_const r.stage (0 : ℝ)]
    apply germ_eq.mpr
    filter_upwards [hz] with k hk
    apply IsLeast.csInf_eq
    exact ⟨⟨le_rfl, by simp [hk]⟩, fun _ h => h.1⟩
  refine ⟨⟨∅, Set.finite_empty, ?_⟩, ?_, ?_⟩
  · change ∀ᶠ k in base r.stage, ∀ i j b, (a k i j).coeff b ≠ 0 → b ∈ (∅ : Set Gate)
    filter_upwards [hz] with k hk
    simp [hk]
  · change ∀ᶠ k in base r.stage, ∀ i j b, IsIntegral ℤ ((a k i j).coeff b)
    filter_upwards [hz] with k hk
    simp [hk, isIntegral_zero]
  · refine ⟨0, ?_⟩
    rw [hh, abs_zero, pow_zero, one_mul]
    exact abs_nonneg _

end

private theorem goodScalar [TapeTheory] {D : Script} (S : Square D) :
    ∃ x : NSA.Hy D.K, x ≠ 0 ∧ Op.Good D.n (Op.scalar x : D.R) := by
  classical
  by_contra h
  have hm : S.Module ⊤ := by
    intro f _ _ w w' _
    exact le_top
  have hc : S.PrefixClosed ⊤ := by
    intro w w' _
    exact Stage.Obj.Hom.comap_top _
  have hlen (w : ℝ) : len ((⊤ : S.Sections) w) = max w 0 := S.V_vol w
  have hl := S.tape_valid.len_support hm hc 1 0
  have hg := S.tape_valid.len_gen hm hc (s := 1) (w := 2) (by norm_num)
  rw [hlen, hlen] at hl
  rw [hlen] at hg
  let f : D.R := Op.scalar (0 : NSA.Hy D.K)
  have sub : S.gen ⊤ 1 2 ≤ (S.send f 1 2).map ⊤ := by
    unfold Square.gen
    refine iSup_le fun T => iSup_le fun ht => iSup_le fun hs => iSup_le fun _ => ?_
    obtain ⟨x, rfl⟩ := hs
    have hx : x = 0 := by
      by_contra hn
      exact h ⟨x, hn, ht⟩
    subst x
    exact le_rfl
  have hu := len_mono sub
  rw [Stage.Obj.Hom.len_map, gap, Stage.Obj.len_top, S.V_vol] at hu
  have hn := Stage.Obj.Cut.len_nonneg (S.send f 1 2).ker
  norm_num at hl hg hu
  linarith only [hl, hg, hu, hn]

private theorem branchCover {D : Script} {C : Stage} (V : C.Obj) (P : BAction D V)
    (h0 : Op.Rat D.n (0 : D.R)) (h1 : Op.Rat D.n (1 : D.R))
    [Fintype D.Br] : V.vol ≤ ∑ b : D.Br, len (P.branch b ⊤) := by
  classical
  have rat (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
    intro b
    unfold scriptProj
    split
    · exact h1
    · exact h0
  have bound (t : Finset D.Br) :
      len ((P.pr (t : Set D.Br)).map ⊤) ≤ ∑ b ∈ t, len (P.branch b ⊤) := by
    induction t using Finset.induction_on with
    | empty =>
      have he : scriptProj D ∅ = 0 := by funext b; simp [scriptProj]
      have hr := rat ∅
      rw [he] at hr
      have ha := P.act_add hr hr
      rw [zero_add] at ha
      have hz : P.act 0 = 0 := add_left_cancel (ha.symm.trans (add_zero _).symm)
      have hb : (P.pr (↑(∅ : Finset D.Br))).map ⊤ = ⊥ := by
        rw [Finset.coe_empty, BAction.pr, he, hz]
        apply le_bot_iff.mp
        exact Stage.Obj.Hom.map_le.mpr fun _ _ => Stage.Obj.Cut.mem_bot.mpr rfl
      rw [hb, Stage.Obj.Cut.len_bot, Finset.sum_empty]
    | @insert b t hbt ih =>
      have he : scriptProj D (↑(insert b t : Finset D.Br)) =
          scriptProj D {b} + scriptProj D (↑t) := by
        funext i
        by_cases hi : i = b
        · subst i
          simp [scriptProj, hbt]
        · simp [scriptProj, hi]
      have ha : P.pr (↑(insert b t : Finset D.Br)) = P.pr {b} + P.pr (↑t) := by
        unfold BAction.pr
        rw [he, P.act_add (rat _) (rat _)]
      let X := P.branch b ⊤
      let Y := (P.pr (↑t)).map ⊤
      have hs : (P.pr (↑(insert b t : Finset D.Br))).map ⊤ ≤ X ⊔ Y := by
        rw [ha]
        apply Stage.Obj.Hom.map_le.mpr
        intro x hx
        exact Stage.Obj.Cut.mem_sup.mpr
          ⟨_, (P.pr {b}).map_mem hx, _, (P.pr (↑t)).map_mem hx, rfl⟩
      rw [Finset.sum_insert hbt]
      refine (len_mono hs).trans (le_trans ?_ (add_le_add le_rfl ih))
      change len (X ⊔ Y) ≤ len X + len Y
      rw [← len_val]
      exact le_add_of_nonneg_left (Stage.Obj.Cut.len_nonneg _)
  have hu : P.pr (↑(Finset.univ : Finset D.Br)) = V.id := by
    have he : scriptProj D (↑(Finset.univ : Finset D.Br)) = 1 := by
      funext b
      simp [scriptProj]
    rw [BAction.pr, he, P.act_one]
  have hb := bound Finset.univ
  rw [hu, Stage.Obj.Hom.id_map] at hb
  exact hb

private theorem noFolded [TapeTheory] {D : Script} (S : FoldedSq D) : False := by
  classical
  letI : Fintype D.Br := Fintype.ofFinite _
  obtain ⟨x, hx, hgood⟩ := goodScalar S.toSquare
  have h0 : Op.Rat D.n (0 : D.R) :=
    ⟨x, hx, hgood, by rw [mul_zero]; exact goodZeroOp D⟩
  have h1 : Op.Rat D.n (1 : D.R) := ⟨x, hx, hgood, by rw [mul_one]; exact hgood⟩
  let s := S.long 0
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  obtain ⟨w, hw'⟩ := S.surj s
  have ha : History.Active ([] : S.tape.Hist) := by simp [History.Active, History.At]
  have hb : History.On S.Good ([] : S.tape.Hist) := by simp [History.On]
  have hv := S.tie.ev_le ha hb s w
  rw [S.tape_valid.sol_nil, Pi.top_apply, Stage.Obj.Hom.map_top,
    Stage.Obj.Hom.range_eq_top.mpr hw'] at hv
  have hview := top_unique hv
  have hlen (b : D.Br) :
      len ((S.slot s).branch b ⊤) ≤ s.val.width / scriptG D := by
    have he := S.tie.len_branch s b (S.tie.good_hn ha hb w)
    rw [hview] at he
    rw [he]
    have ht := len_le_total (S.tape.hn [] w)
    rw [S.tape_valid.total_cut] at ht
    have hg : 0 < scriptG D := by
      unfold scriptG
      exact add_pos_of_pos_of_nonneg (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _)))
        (Nat.cast_nonneg _)
    exact mul_le_of_le_one_right (div_pos hw hg).le ht
  have hcov := branchCover (S.slot s).obj (S.slot s).toBAction h0 h1
  rw [S.slot_vol] at hcov
  have h := hcov.trans (Finset.sum_le_sum fun b _ => hlen b)
  have hcard : Fintype.card D.Br = Module.finrank ℚ D.K :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank ℚ D.K)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_div_assoc] at h
  have hp : 0 < Real.log (1 + Real.exp 1) :=
    Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))
  have hg : 0 < scriptG D := add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _)
  have bad := (le_div_iff₀ hg).mp h
  unfold scriptG at bad
  linarith only [bad, mul_pos hw hp]



open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvImpossibleV1
open Filter

noncomputable section
namespace InvAux

abbrev SF := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Stage.first
abbrev Smp := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Sample

theorem idxGe (k : ℕ) : ∀ᶠ i in base SF, k ≤ i.idx := by
  have h := Conjectures.Bsd.ShaAvArenaV2.ShelfModel.idx_ge (fun _ => k)
  exact h

def pE (i : Smp) : ℕ := i.idx ^ (1000000000 + 1)
def qb (i : Smp) : ℕ := 2 ^ pE i
def cardF (i : Smp) : ℕ := 2 ^ (i.idx * qb i)

def mS : Hy ℕ := germ SF cardF
def SS : Obj.{0} := HFin mS

theorem tokSS : SS.token = g SF (fun i => Fin (cardF i)) := by
  rw [SS, HFin, Obj.token_ofToken, mS, germ, Equiv.apply_symm_apply]
  exact G.map_g _ _ _

theorem tokFin : (FintObj SS).token = g SF (fun i => Fintype (Fin (cardF i))) := by
  rw [FintObj, obj₁, Obj.token_ofToken, tokSS]
  exact G.map_g _ _ _

theorem tokDec : (DecEqObj SS).token = g SF (fun i => DecidableEq (Fin (cardF i))) := by
  rw [DecEqObj, obj₁, Obj.token_ofToken, tokSS]
  exact G.map_g _ _ _

instance idxSS : HIdx SS where
  idxFin := fromPayload _ (pay SF (fun i => (inferInstance : Fintype (Fin (cardF i)))))
    ((tok_pay _ _).trans tokFin.symm)
  idxDec := fromPayload _ (pay SF (fun i => (inferInstance : DecidableEq (Fin (cardF i)))))
    ((tok_pay _ _).trans tokDec.symm)

theorem cardF_pos (i : Smp) : 0 < cardF i := by
  unfold cardF; positivity

theorem neSS : Nonempty SS :=
  ⟨fromPayload _ (pay SF (fun i => (⟨0, cardF_pos i⟩ : Fin (cardF i))))
    ((tok_pay _ _).trans tokSS.symm)⟩

theorem hcardSS : hcard SS = germ SF cardF := by
  rw [hcard, tokSS]
  change germ SF (fun i => Nat.card (Fin (cardF i))) = germ SF cardF
  apply germ_eq.mpr
  exact Eventually.of_forall fun i => Nat.card_eq_fintype_card.trans (Fintype.card_fin _)

def nn : Hy ℕ := scriptQN 1000000000

theorem nnEq : nn = germ SF (fun i => 2 ^ qb i) := by
  simp only [nn, scriptQN, scriptQbits, scriptIdx, hyMap_germ]
  rfl

theorem zeroGerm (x : Smp → ℝ) (hx : ∀ᶠ i in base SF, 0 ≤ x i) : (0 : Hy ℝ) ≤ germ SF x := by
  change hyPred₂ (· ≤ ·) (std 0) (germ SF x)
  rw [← germ_const SF (0 : ℝ)]
  exact (hyPred₂_iff (· ≤ ·)).mpr hx

theorem twoGerm : (2 : Hy ℝ) = germ SF (fun _ => (2 : ℝ)) := by
  rw [germ_const]
  change std ((2 : ℕ) : ℝ) = std (2 : ℝ)
  norm_num

theorem muchG (x y : Smp → ℝ) (hx : ∀ᶠ i in base SF, 0 ≤ x i)
    (h : ∀ k : ℕ, ∀ᶠ i in base SF, 2 ^ k * x i < y i) :
    Much 2 (germ SF x) (germ SF y) := by
  rintro ⟨k, hk⟩
  have h2 : |(2 : Hy ℝ)| = 2 := abs_of_pos two_pos
  rw [h2, max_self, abs_of_nonneg (zeroGerm x hx), twoGerm] at hk
  have hk' := (le_abs_self _).trans hk
  change hyPred₂ (· ≤ ·) (germ SF y)
    (hyMap₂ (· * ·) (hyMap (fun z => z ^ k) (germ SF fun _ => (2 : ℝ))) (germ SF x)) at hk'
  rw [hyMap_germ, hyMap₂_germ, hyPred₂_iff] at hk'
  obtain ⟨i, h1, h2⟩ := ((h k).and hk').exists
  exact absurd h2 (not_le.mpr h1)


theorem pE_ge (i : Smp) : i.idx ≤ pE i := Nat.le_self_pow (by norm_num) _

theorem hnnR : hnatToReal nn = germ SF (fun i => ((2 ^ qb i : ℕ) : ℝ)) := by
  rw [nnEq, hnatToReal, hyMap_germ]

theorem hcardR : hnatToReal (hcard SS) = germ SF (fun i => ((cardF i : ℕ) : ℝ)) := by
  rw [hcardSS, hnatToReal, hyMap_germ]

theorem fitsLarge : Much 2 (1 : Hy ℝ) (hnatToReal nn) := by
  rw [hnnR, show (1 : Hy ℝ) = germ SF (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  refine muchG _ _ (Eventually.of_forall fun _ => zero_le_one) fun k => ?_
  filter_upwards [idxGe (k + 1)] with i hi
  rw [mul_one]
  have h1 : k < qb i := by
    have := pE_ge i
    have := Nat.lt_two_pow_self (n := pE i)
    unfold qb; omega
  have h2 : (2 : ℝ) ^ k < (2 : ℝ) ^ qb i := pow_lt_pow_right₀ (by norm_num) h1
  exact_mod_cast h2

theorem three_lt (P : ℕ) (hP : 4 ≤ P) : 3 * P < 2 ^ P := by
  induction P, hP using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem fitsSmall : Much 2 (hlog (hnatToReal (hcard SS))) (hnatToReal nn) := by
  rw [hnnR, hcardR, hlog, hyMap_germ]
  refine muchG _ _ (Eventually.of_forall fun i => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cardF_pos i).ne')) fun k => ?_
  filter_upwards [idxGe (k + 4)] with i hi
  have hp := pE_ge i
  have hc : Real.log ((cardF i : ℕ) : ℝ) = (i.idx * qb i : ℕ) * Real.log 2 := by
    rw [cardF, Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [hc]
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 2 ^ k * (i.idx * qb i) < 2 ^ qb i := by
    have e1 : 2 ^ k * (i.idx * qb i) ≤ 2 ^ i.idx * (2 ^ i.idx * 2 ^ pE i) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.mul_le_mul (Nat.lt_two_pow_self).le le_rfl
    have e2 : 2 ^ i.idx * (2 ^ i.idx * 2 ^ pE i) = 2 ^ (i.idx + i.idx + pE i) := by
      rw [pow_add, pow_add]; ring
    have e3 : i.idx + i.idx + pE i < qb i := by
      have := three_lt (pE i) (by omega)
      unfold qb; omega
    have e4 : 2 ^ (i.idx + i.idx + pE i) < 2 ^ qb i := Nat.pow_lt_pow_right (by norm_num) e3
    omega
  have hR : (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) < ((2 ^ qb i : ℕ) : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) := by positivity
  calc (2 : ℝ) ^ k * (((i.idx * qb i : ℕ) : ℝ) * Real.log 2)
      = ((2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ)) * Real.log 2 := by ring
    _ ≤ (2 : ℝ) ^ k * ((i.idx * qb i : ℕ) : ℝ) := mul_le_of_le_one_right hpos hl.le
    _ < _ := hR

theorem roomSS : Room SS nn := by
  refine ⟨⟨germ SF (fun i => i.idx * qb i), ?_⟩, fun k => ?_⟩
  · rw [hcardSS, hyMap_germ]; rfl
  · rw [hcardSS, nnEq, hyMap_germ]
    change hyPred₂ (· ≤ ·) _ _
    rw [hyPred₂_iff]
    filter_upwards [idxGe k] with i hi
    rw [← pow_mul, cardF, mul_comm (i.idx)]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hi)


abbrev KQ := CyclotomicField 4 ℚ

instance neZ4 : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩

instance cycKQ : IsCyclotomicExtension {4} ℚ KQ := CyclotomicField.isCyclotomicExtension 4 ℚ

theorem existsI : ∃ x : KQ, x ^ 2 = -1 := by
  have hz := IsCyclotomicExtension.zeta_spec 4 ℚ KQ
  refine ⟨IsCyclotomicExtension.zeta 4 ℚ KQ, ?_⟩
  set z := IsCyclotomicExtension.zeta 4 ℚ KQ
  have h4 : (z ^ 2) * (z ^ 2) = 1 := by
    rw [← pow_add]; exact hz.pow_eq_one
  have hne : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
  rcases mul_self_eq_one_iff.mp h4 with h | h
  · exact absurd h hne
  · exact h

theorem twoPowLe (y : ℕ) (hy : 32 ≤ y) : 2 * y ^ 4 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have hm3 : 32 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
      have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    rw [pow_succ 2 m]; omega

theorem cloudNat (i : Smp) (hi : 32 ≤ i.idx) :
    i.idx * qb i ≤ 2 ^ (2 ^ (i.idx ^ (510000000 + 1)) / i.idx ^ 650000000) := by
  set x := i.idx with hx
  have hx1 : 1 ≤ x := by omega
  have hP : x ≤ pE i := pE_ge i
  have hA : (x + pE i) * x ^ 650000000 ≤ 2 ^ (x ^ (510000000 + 1)) := by
    have e1 : (x + pE i) * x ^ 650000000 ≤ 2 * x ^ (1000000000 + 1 + 650000000) := by
      rw [pow_add x (1000000000 + 1)]
      have : x + pE i ≤ 2 * x ^ (1000000000 + 1) := by
        have h : pE i = x ^ (1000000000 + 1) := rfl
        omega
      calc (x + pE i) * x ^ 650000000 ≤ 2 * x ^ (1000000000 + 1) * x ^ 650000000 :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have e2 : x ^ (1000000000 + 1 + 650000000) ≤ (x ^ (510000000 + 1)) ^ 4 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hx1 (by norm_num)
    have e3 : 32 ≤ x ^ (510000000 + 1) := hi.trans (Nat.le_self_pow (by norm_num) _)
    have e4 := twoPowLe _ e3
    omega
  have hB : x + pE i ≤ 2 ^ (x ^ (510000000 + 1)) / x ^ 650000000 :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hA
  calc x * qb i ≤ 2 ^ x * 2 ^ pE i := Nat.mul_le_mul (Nat.lt_two_pow_self).le le_rfl
    _ = 2 ^ (x + pE i) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hB

theorem cloudSS : hnatToReal (hcard SS) ≤ scriptCloud 650000000 := by
  rw [hcardR]
  simp only [scriptCloud, scriptSlack, hexp, hnatToReal, scriptQbits, scriptIdx, hyMap_germ,
    hyMap₂_germ]
  change hyPred₂ (· ≤ ·) _ _
  rw [hyPred₂_iff]
  filter_upwards [idxGe 32] with i hi
  have hN := cloudNat i hi
  set M := 2 ^ (2 ^ (i.idx ^ (510000000 + 1)) / i.idx ^ 650000000) with hM
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  calc ((cardF i : ℕ) : ℝ) = (2 : ℝ) ^ (i.idx * qb i) := by rw [cardF]; push_cast; rfl
    _ ≤ (Real.exp 1) ^ (i.idx * qb i) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((i.idx * qb i : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp ((M : ℕ) : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hN)

def DD : Script where
  K := KQ
  field := inferInstance
  numberField := inferInstance
  galois := IsCyclotomicExtension.isGalois {4} ℚ KQ
  S := SS
  n := nn
  idx := idxSS
  ne := neSS
  fits := ⟨fitsLarge, fitsSmall⟩

theorem invDD : scriptInvites DD := ⟨existsI, rfl, cloudSS⟩

theorem roomDD : Room DD.S DD.n := roomSS

end InvAux
end

theorem Conjectures.Bsd.ShaAvImpossibleV2GlueToArena : (Conjectures.Bsd.ShaAvImpossibleV2.BlockGlueImpossibleToArenaTheoryV2) := by
  intro _ _ _ _ _ _ _
  obtain ⟨C, _, h⟩ := InitialTheory.start
  obtain ⟨S, _⟩ := h InvAux.DD InvAux.invDD InvAux.roomDD
  exact (noFolded S.toFoldedSq).elim
