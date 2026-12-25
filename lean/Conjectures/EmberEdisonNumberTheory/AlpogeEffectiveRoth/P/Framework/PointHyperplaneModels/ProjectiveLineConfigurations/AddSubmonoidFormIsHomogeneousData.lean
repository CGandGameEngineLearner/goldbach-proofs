module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapDomainEqDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
namespace FinRotateCeilSubNatCastTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (c : TopIntSmulSubData M)

def subInProof_30 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure AddSubmonoidFormIsHomogeneousData (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (subInProof_30 c m).1
  fix : ∀ w, (fun _ => w) ∈ (subInProof_30 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

theorem tEqPolynomial (m : ℤ) : ∃ π, AddSubmonoidFormIsHomogeneousData c m π := by
  obtain ⟨π, idem, supportIdentity, sum, evalDistinct, up, -, keep⟩ := c.iccIff
  have mulEqSub_2 : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have hTrunc : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (supportIdentity i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (subInProof_30 c i).1 := fun i w => (evalDistinct i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ subInProof_3 (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [hTrunc i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [mulEqSub_2]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (evalDistinct m).ge hw
    rw [← congrFun e ()]
    exact mulEqSub_2 m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, hTrunc i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, mulEqSub_2, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem stepEqBot_17 (m : ℤ) : c.z.step (m + 1) ⊓ subInProof_30 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := tEqPolynomial c m
  exact le_bot_iff.1 fun x hx => subIff_3.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem botIdentity_32 {m : ℤ} (h : m < -c.R) : subInProof_30 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.isIntegralIff.2.2.le))

theorem rangeBound_22 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ subInProof_30 c (c.R - i)) : ∑ i ∈ Finset.range N, rank (Y i) ≤ rank T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, rank (Y i) ≤ rank (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using valueNonneg_5 _
    | succ n ih =>
      have h₁ := rank_sup_add_rank_inf (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (stepEqBot_17 c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, FiniteMassSubmoduleSystem.rank_bot] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), powLePowLeftSuccLeSuccLe h₃]
  exact (h N le_rfl).trans (powLePowLeftSuccLeSuccLe inf_le_left)

theorem stepBoundInProof_28 {x : M.F} {R q : ℕ} (hx : IsIntegerStepWithin x R) (hq : q ≠ 0) (m a : ℤ) :
    subInProof_30 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.stepEqIcc (c.isIntegralIff.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [L2Filtration.stepBoundInProof (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem arithmeticActionEqCastLE {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem AddSubmonoidFormIsHomogeneousData.ltOrGeBotLeMem {𝔟 : SaturatedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction M.W (symPowMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : AddSubmonoidFormIsHomogeneousData c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.subInProof_12 g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.subInProof_12 g c) ((botIdentity_32 c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.oneLeValuation g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := SubmoduleSystem.Sub.map _ _) ⟨arithmeticAction M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).comap (symPowMatrix g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (iffEquivIdentity _ _).2 fun i' => ?_
      rw [arithmeticActionEqCastLE]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [coordImpl, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [coordImpl, arithmeticActionEqCastLE]
  rw [← SaturatedFamily.stepIdentity_29 hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := addIff_3.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (SaturatedFamily.submonoidEndComapBound hg 𝔟 c) _ hy.1

theorem rangeIdentity_26 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem rangeIdentity_28 (hx : IsIntegerStepWithin x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, rank (x.step (R - i)) = x.firstMoment + (N - R) * M.mass ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * rank (x.step (R - i)) =
      (radius x ^ 2 + (2 * (N - R) + 1) * x.firstMoment + (N - R) * (N - R + 1) * M.mass) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.addEqRange
    have h₂ := hx.powEqFinrank
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * rank (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * rank (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), rank (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : rank (x.step (R - N)) = M.mass := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← rangeIdentity_26] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem rangeLeAdd_4 (hx : IsIntegerStepWithin x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), rank (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ResidueGeometry.onePoint_11 x a + ResidueGeometry.onePoint_10 x a := by
  have h := (rangeIdentity_28 hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * rank (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (valueNonneg_5 _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * rank (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * rank (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [rangeIdentity_26, Nat.cast_choose_two, ResidueGeometry.onePoint_11, ResidueGeometry.onePoint_10]
  push_cast at h h₀ ⊢
  linarith

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.BinaryForms
