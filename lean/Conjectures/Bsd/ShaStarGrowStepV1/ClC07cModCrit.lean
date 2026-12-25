import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC02QPrice
import Conjectures.Bsd.ShaStarGrowStepV1.ClC06aPriceOps
import Conjectures.Bsd.ShaStarGrowStepV1.ClC07bModCost

noncomputable section

namespace Conjectures.Bsd.SgCloneCompactV1.Mod

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCloneCompactV1
open Conjectures.Bsd.SgCloneCompactV1.P
open Filter Topology


def ModRespects {S : Type} {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout S X} {t : X → ℚ} {M : Layout S Y} {u : Y → ℚ},
    Comparison L t M u → p.val L t ≤ p.val M u

lemma ModRespects.preserves {S : Type} [Finite S] {W : Finset S → ℝ} {p : Price W (trivAV ℚ)} (h : ModRespects p) :
    ∀ {I : Type} [Finite I] (f : I → S) {X Y : Type} [Finite X] [Finite Y]
      {L : Layout I X} {t : X → ℚ} {M : Layout I Y} {u : Y → ℚ},
      Comparison L t M u → p.val (L.map f) t ≤ p.val (M.map f) u :=
  fun f _ _ _ _ _ _ _ _ hc => h (hc.map f)

-- === Separate ===






variable {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y]
  {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}

namespace Separation
namespace Point

variable (p : Point S)

lemma eq_zero (x) : p.q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    have := p.mono (Pre.res (Obj.Res.one hn))
    rw [map_one, h] at this
    exact one_pos.not_ge this
  · rintro rfl
    exact p.zero

lemma log_le (h : Comparison L t M u) :
    logBot (p.q (item L t)) ≤ logBot (p.q (item M u)) :=
  logBot_mono (p.nonneg _) (p.mono (Pre.item_iff.mpr h))

lemma log_smul (L : Layout S X) (c : ℚ) (t : X → ℚ) :
    logBot (p.q (item L (c • t))) =
      logBot (trivAV ℚ c) + logBot (p.q (item L t)) := by
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, show item L 0 = 0 from Raw.obj_zero.mpr rfl, p.zero, map_zero]
    simp
  rw [trivAV_eq_one hc, logBot_one, zero_add,
    show c • t = fun x => t x * c from funext (fun _ => mul_comm ..)]
  exact le_antisymm (p.log_le (Comparison.scalar _ _ _))
    (p.log_le (Comparison.unscale _ _ hc))

def generalized : QPrice S (trivAV ℚ) true 1 where
  val L t := logBot (p.q (item L t))
  val_eq_bot := logBot_eq_bot.trans ((p.eq_zero _).trans Raw.obj_zero)
  val_tmul L M t u := by rw [← item_mul, map_mul, logBot_mul]
  val_smul L c t := by rw [scaleBot_one]; exact p.log_smul L c t
  mono_kernel hf _ h :=
    p.log_le (Comparison.of_res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
  binary _ _ := by
    refine ⟨Real.log 4, ?_⟩
    intro X _ L _ t u
    apply (logBot_mono (p.nonneg _) (p.binary L t u)).trans
    rw [logBot_mul, logBot_of_ne_zero (by norm_num : (4:ℝ) ≠ 0), add_comm]
    refine add_le_add ?_ le_rfl
    rcases max_choice (p.q (item L t)) (p.q (item L u)) with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

def price : Price p.generalized.width (trivAV ℚ) :=
  p.generalized.toUnitPrice (trivAV_ultra _)

lemma respects : ModRespects p.price := fun h => p.log_le h

end Point
end Separation
open Separation


theorem comparison_of_prices
    (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (hlabel : M.Res u (Layout.shared id Bool) (shared S Bool ℚ))
    {k : ℕ} (hk : 0 < k)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), ModRespects p →
      p.val M u ≤ ↑(Real.log 2) → p.val L t < ↑(k * Real.log 2)) :
    ∀ᶠ n : ℕ in atTop, Comparison (L.pow n) (tpow t n)
      (M.pow (k*n)) (tpow u (k*n)) := by
  let d : UnitData S := ⟨Raw.of M u, hu, hunit, hlabel⟩
  rcases separate d (Raw.of L t).obj hk with good | ⟨p,pu,pt⟩
  · refine good.mono fun n hn => ?_
    rw [← Raw.power_obj, ← Raw.power_obj, Pre.obj] at hn
    exact hn
  have bu : p.price.val M u ≤ ↑(Real.log 2) := by
    rw [← logBot_of_ne_zero (by norm_num : (2:ℝ) ≠ 0)]
    exact logBot_mono (p.nonneg _) pu
  have bad := h p.price p.respects bu
  rw [← Real.log_pow, ← logBot_of_ne_zero (by positivity : (2:ℝ) ^ k ≠ 0)] at bad
  exact False.elim (bad.not_ge (logBot_mono (by positivity) pt))


-- === Normalization ===
lemma Comparison.zero (L : Layout S X) (M : Layout S Y) (u : Y → ℚ) :
    Comparison L 0 M u := by
  let := Fintype.ofFinite Y
  apply Comparison.of_res
  change M.Res u L (fun _ => 0)
  simpa using Layout.res_kernel u ((M.prod L).pure_const (0 : ℚ))

lemma exists_price (S : Type) [Finite S] [Nonempty S] :
    ∃ (W : Finset S → ℝ) (p : Price W (trivAV ℚ)), ModRespects p := by
  classical
  have mono {X Y : Type} [Finite X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}
      (h : Comparison L t M u) :
      (if t = 0 then ⊥ else (0 : WithBot ℝ)) ≤ (if u = 0 then ⊥ else 0) := by
    split
    · exact bot_le
    · rename_i ht
      rw [ite_eq_right (h.ne_zero ht)]
  let q : QPrice S (trivAV ℚ) true 1 := {
    val := fun _ t => if t = 0 then ⊥ else 0
    val_eq_bot := by intros; simp
    mono_kernel := fun hf _ h =>
      mono (Comparison.of_res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
    val_tmul := by
      intro X Y _ _ L M t u
      rcases eq_or_ne t 0 with rfl | ht
      · rw [show tmul 0 u = (0 : X × Y → ℚ) from funext (by simp)]
        simp
      rcases eq_or_ne u 0 with rfl | hu
      · rw [show tmul t 0 = (0 : X × Y → ℚ) from funext (by simp)]
        simp
      simp [tmul_ne_zero ht hu, ht, hu]
    val_smul := by
      intro X _ L c t
      by_cases h : c = 0
      · simp [h]
      · simp [trivAV_eq_one h, h]
    binary := fun _ _ => ⟨0, by
      intro X _ L _ t u
      rw [WithBot.coe_zero, add_zero]
      by_cases ht : t = 0
      · simp [ht]
      · refine le_trans ?_ (le_max_left ..)
        rw [ite_eq_right ht]
        split <;> simp⟩
  }
  exact ⟨q.width, q.toUnitPrice (trivAV_ultra _), fun h => mono h⟩

lemma normalize (L : Layout S X) (ht : t ≠ 0) :
    ∃ t', (∀ x, Whole (t' x)) ∧ (∃ x, t' x = 1) ∧
      Comparison L t L t' ∧ Comparison L t' L t := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨x₀,hx⟩ := Function.ne_iff.mp ht
  change t x₀ ≠ 0 at hx
  let r x := t x * (t x₀)⁻¹
  obtain ⟨d,hd,clear⟩ := Whole.clear r
  let f (a : ℚ) s x := if L.coord s x = L.coord s x₀ then 1 else a
  let g (a : ℚ) x := ∏ s, f a s x
  have pure (a) : L.Pure (g a) :=
    Layout.pure_prod fun s _ =>
      ((L.at_coord s).then_apply (fun i => if i = L.coord s x₀ then 1 else a)).pure
  have unit : r x₀ * g d x₀ = 1 := by simp [g, f, r, hx]
  refine ⟨fun x => r x * g d x, ?_, ⟨_,unit⟩, ?_, ?_⟩
  · intro x
    dsimp only
    by_cases e : x = x₀
    · rw [e, unit]
      exact Whole.one
    obtain ⟨s,hs⟩ := not_forall.mp (mt L.separate e)
    have hs' : f d s x = d := ite_eq_right (mt (L.coord_eq_iff ..).mp hs)
    dsimp only [g]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ s, hs', ← mul_assoc]
    refine (clear x).mul (Whole.prod fun i _ => ?_)
    unfold f
    split
    · exact Whole.one
    · exact Whole.natCast _
  · refine (Comparison.unscale _ _ (inv_ne_zero hx)).trans (Comparison.of_res ?_)
    have eq : (fun x => r x * g d x * g (d:ℚ)⁻¹ x) = r := by
      funext x
      have h (s) : f d s x * f (d:ℚ)⁻¹ s x = 1 := by
        unfold f
        split
        · simp
        · exact mul_inv_cancel₀ (by positivity)
      rw [mul_assoc]
      simp only [g, ← Finset.prod_mul_distrib, h, Finset.prod_const_one, mul_one]
    exact (congrArg (L.Res (fun x => r x * g d x) L) eq).mp
      (Layout.res_mul _ (pure _))
  · exact (Comparison.of_res (Layout.res_mul r (pure d))).trans
      (Comparison.scalar _ _ _)


-- === Criterion ===






variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {t : X → ℚ} {u : Y → ℚ}

private abbrev bit (S : Type) := Layout.shared (id : S → S) Bool
private abbrev diag (S : Type) := shared S Bool ℚ

private lemma diag_small (x) : Small 0 (diag S x) := by
  unfold diag shared
  split
  · exact Small.one
  · exact Small.zero

private lemma costing [Fintype S] [Nonempty S] [Finite X] [Finite Y]
    {W : Finset S → ℝ} (p : Price W (trivAV ℚ))
    (h : p.val L t ≤ p.val M u)
    (hs : p.val (M.prod (bit S)) (tmul u (diag S)) ≤ ↑(Real.log 2)) :
    p.val L t < ↑(Real.log 2) := by
  classical
  have hw := p.width_nonneg Finset.univ Finset.univ_nonempty
  rcases hw.eq_or_lt with e | hw
  · have h₀ := pr_val_le_of_entry_le p (L := L) (T := t) (b := 0) Finset.univ_nonempty
      (by simp) (fun x => by
        rw [← logBot_one]
        exact logBot_mono ((trivAV ℚ).nonneg _) (trivAV_le_one _))
    rw [← e, zero_mul, zero_add] at h₀
    exact h₀.trans_lt (WithBot.coe_lt_coe.mpr (Real.log_pos one_lt_two))
  · have cost : p.val (bit S) (diag S) = ↑(W Finset.univ * Real.log 2) := by
      simpa using pr_val_shared p id Bool
    rw [p.val_tmul, cost] at hs
    by_contra! hn
    have he := (add_le_add (hn.trans h) le_rfl).trans hs
    rw [← WithBot.coe_add, WithBot.coe_le_coe, add_le_iff_nonpos_right] at he
    exact (mul_pos hw (Real.log_pos one_lt_two)).not_ge he

private lemma slack [Fintype S] [Nonempty S] [Finite X] [Finite Y]
    (ht : ∀ x, Whole (t x)) (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), ModRespects p → p.val L t ≤ p.val M u) :
    Comparison L t (M.prod (bit S)) (tmul u (diag S)) := by
  obtain ⟨y,hy⟩ := hunit
  have whole x : Whole (tmul u (diag S) x) := by
    have := (diag_small x.2).whole
    rw [pow_zero, mul_one] at this
    exact (hu x.1).mul this
  have unit : ∃ x, tmul u (diag S) x = 1 :=
    ⟨(y,fun _ => true), by simp [diag, shared, hy]⟩
  have label : (M.prod (bit S)).Res (tmul u (diag S)) (bit S) (diag S) := by
    have f : (bit S).Local (M.prod (bit S)) (fun z => (y,z)) :=
      fun _ _ _ h => ⟨M.refl .., h⟩
    simpa [hy] using Layout.res_pull (tmul u (diag S)) f
  have a := comparison_of_prices (L := L) (t := t) whole unit label Nat.zero_lt_one
    (fun p hp hs => by simpa using costing p (h p hp) hs)
  obtain ⟨n,hn,cmp⟩ := ((eventually_gt_atTop 0).and a).exists
  rw [one_mul] at cmp
  exact Comparison.root_base hn ht unit cmp

private lemma integral [Fintype S] [Nonempty S] [Finite X] [Fintype Y]
    (ht : ∀ x, Whole (t x)) (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), ModRespects p → p.val L t ≤ p.val M u) :
    Comparison L t M u := by
  classical
  refine Comparison.of_blocks ht hunit (fun c hc => ?_)
  let d := Fintype.card (S → Bool)
  let q := c * (1+d)
  have hq : 0 < q := by unfold q; positivity
  have cmp := slack (L := L.pow q) (M := M.pow q)
    (whole_pow ht q) (whole_pow hu q) (unit_pow hunit q) (fun p hp => by
      rw [fp_val_tpow p.toFlexPrice, fp_val_tpow p.toFlexPrice]
      exact nsmul_le_nsmul_right (h p hp) q)
  obtain ⟨k,a⟩ := cmp.get (c*q) Nat.zero_lt_one
  refine ⟨k+d,q,hq,a.mono fun n ap => ?_⟩
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q → Y) (fun _ => S → Bool)
  have loc : (((M.pow q).pow n).prod ((bit S).pow n)).Local
      (((M.pow q).prod (bit S)).pow n) e.symm :=
    fun _ _ _ h i => ⟨h.1 i,h.2 i⟩
  have eq x : tmul (tpow (tpow u q) n) (tpow (diag S) n) x =
      tpow (tmul (tpow u q) (diag S)) n (e.symm x) := Finset.prod_mul_distrib.symm
  have a₁ := ap.pull_eq id ((L.pow q).pow n).local_id e.symm loc (fun _ => rfl) eq
  have a₂ := a₁.discard (Small.pow_entries (diag_small (S := S))) (card_words _ n)
  obtain ⟨f,f1,f2⟩ := repack_mul L t q n
  obtain ⟨g,g1,g2⟩ := repack_mul M u q n
  refine (a₂.pull_eq f f1 g g1 f2 g2).mono (by rw [mul_assoc c q n]) ?_ ?_
  · rw [zero_mul, add_zero, ← add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hq)
  · change n / 1 + d*n ≤ c*(1+d)*n/c
    rw [mul_assoc, Nat.mul_div_cancel_left _ hc, add_mul, one_mul, Nat.div_one]

theorem comparison_iff [Finite S] [Nonempty S] [Finite X] [Finite Y] :
    Comparison L t M u ↔
      ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), ModRespects p → p.val L t ≤ p.val M u := by
  refine ⟨fun h _ _ hp => hp h, fun h => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact Comparison.zero L M u
  have hu : u ≠ 0 := by
    obtain ⟨_,p,hp⟩ := exists_price S
    exact p.val_eq_bot.not.mp
      (ne_bot_of_le_ne_bot (p.val_eq_bot.not.mpr ht) (h p hp))
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  obtain ⟨t',wt,_,tt',t't⟩ := normalize L ht
  obtain ⟨u',wu,unit,uu',u'u⟩ := normalize M hu
  exact tt'.trans ((integral wt wu unit (fun p hp =>
    (hp t't).trans ((h p hp).trans (hp uu')))).trans u'u)


end Conjectures.Bsd.SgCloneCompactV1.Mod
