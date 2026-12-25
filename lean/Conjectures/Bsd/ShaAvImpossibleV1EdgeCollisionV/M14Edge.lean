import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M13Edge

/-!
ShaAV EdgeCollisionV port part 14/20 (10 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Chamber ===
/-!
# Chamber calculus: support, renaming symmetry, disjoint sums
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set

variable {I J : Set ℕ}

lemma Gate.Addr.agree {g : Gate} {p : Equiv.Perm ℕ} (h : g.Addr p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma act_dial_single {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht|ht
  · have e (k) : Finsupp.single k t = t • ones {k} := by simp [Finsupp.smul_single]

    rw [e, e, m.dial_smul ht, m.dial_smul ht, act, gateAct_dil,
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [Finsupp.smul_single]
    rw [e, e, m.dial_smul (neg_nonneg.mpr ht), m.dial_smul (neg_nonneg.mpr ht),
      act, gateAct_dil, m.neg {i} {j} g (by simpa using neg)]

lemma act_dial_emb {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty => simp [m.dial_zero]
    | @insert i S hi ih =>
      obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        m.dial_add, m.dial_add]
      rw [← h i hi', ← ih hs]
      exact gateAct_cadd ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

lemma act_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply m.act_dial_emb
  intro i _ t
  apply m.act_dial_single <;> exact hg.agree (fun _ => by simp)

lemma act_eval_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (z.rename p.toEmbedding) := by
  simp only [eval, Chamber.gate_rename, Chamber.vec_rename, ← m.act_addr hg]
  rw [act, ← gateAct_mul, hg.mul_eq, gateAct_mul]

lemma realize_rename (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval (z.rename e)) = m.eval (z.rename f) := by
  obtain ⟨g,o,p,a,h⟩ := Gate.exists_addr_between e f S.finite_toSet
  exact ⟨g,o,fun z hz => by
    rw [m.act_eval_addr a, ← Chamber.rename_trans, hz.rename_congr
      (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => h _ hi)]⟩

lemma realize_rename_id (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (z.rename e) := by
  simpa using m.realize_rename (.refl ℕ) e S

lemma act_dial_disjoint {g : Gate} (hg : g.On I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  have emb := m.act_dial_emb (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _ = m.dial (Finsupp.single i t)
  have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out := hg.mono sub
  apply m.act_dial_single
  · intro x y
    exact forall₂_congr fun k hk => by
      rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
  · exact out.agree_iff

lemma act_eval_disjoint {g : Gate} {z : Chamber} (hg : g.On I) (hz : z.On J)
    (d : Disjoint I J) : m.act g (m.eval z) = m.eval z := by
  have h := m.act_dial_disjoint hg z.vec (d.mono_right hz.support)
  rw [eval, act, ← gateAct_mul, (hg.commute hz.gate d).eq, gateAct_mul]
  exact congrArg _ h

variable {m} {x y : X}

lemma Ch.fixed {g : Gate} (h : m.Ch J x) (hg : g.On I) (d : Disjoint I J) :
    m.act g x = x := by
  obtain ⟨_,hz,rfl⟩ := h
  exact m.act_eval_disjoint hg hz d

end Meter

namespace Chamber

/-- Sum form; semantic sum for disjoint chambers. -/
def combine (x y : Chamber) : Chamber := ⟨x.gate * y.gate, x.vec + y.vec⟩

lemma On.combine {x y : Chamber} (hx : x.On I) (hy : y.On J) :
    (x.combine y).On (I ∪ J) where
  gate := (hx.gate.mono subset_union_left).mul (hy.gate.mono subset_union_right)
  support := (Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union]; exact union_subset_union hx.support hy.support)

end Chamber

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {x y : Chamber}

lemma eval_combine_left (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial x.vec) = m.eval x := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul, eval]
  exact congrArg _ (m.act_dial_disjoint hy.gate x.vec (d.symm.mono_right hx.support))

lemma eval_combine_right (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial y.vec) = m.eval y := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul]
  exact m.act_eval_disjoint hx.gate hy d

lemma eval_combine (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.eval (x.combine y) = cadd (m.eval x) (m.eval y) := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,
    act, ← gateAct_cadd, ← m.dial_add]
  rfl

lemma pair_eval_disjoint (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d, pair_gateAct]
  exact m.pair_dial_of_disjoint (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

lemma dist_eval_rename (x y : Chamber) (e : ℕ ↪ ℕ) :
    dist (m.eval (x.rename e)) (m.eval (y.rename e)) = dist (m.eval x) (m.eval y) := by
  obtain ⟨g, -, h⟩ := m.realize_rename_id e (x.bits ∪ y.bits)
  rw [← h x (x.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    ← h y (y.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_right)), dist_gateAct]

lemma ch_eval (hx : x.On I) : m.Ch I (m.eval x) := ⟨_,hx,rfl⟩

lemma ch_dial (a : Vec) (h : ↑a.support ⊆ I) : m.Ch I (m.dial a) :=
  ⟨⟨1,a⟩, ⟨Gate.on_one _, h⟩, m.eval_one a⟩

lemma ch_zero (I : Set ℕ) : m.Ch I 0 :=
  m.dial_zero ▸ m.ch_dial 0 (by simp)

variable {m} {x y : X}

lemma Ch.mono (hx : m.Ch I x) (le : I ⊆ J) : m.Ch J x := by
  obtain ⟨_,h,rfl⟩ := hx
  exact m.ch_eval (h.mono le)

lemma Ch.dil (hx : m.Ch I x) (s : ℝ) : m.Ch I (dil s x) := by
  rcases le_total s 0 with h|h
  · rw [dil_nonpos h]; exact m.ch_zero I
  obtain ⟨z,hz,rfl⟩ := hx
  rw [m.dil_eval h]
  exact m.ch_eval ⟨hz.gate, (Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩

lemma Ch.act (hx : m.Ch I x) {g : Gate} (hg : g.On I) : m.Ch I (m.act g x) := by
  obtain ⟨_,h,rfl⟩ := hx
  rw [m.act_eval]
  exact m.ch_eval ⟨hg.mul h.gate,h.support⟩

lemma Ch.cadd (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    m.Ch (I ∪ J) (cadd x y) := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  rw [← m.eval_combine h k d]
  exact m.ch_eval (h.combine k)

lemma Ch.pair_eq_zero (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    pair x y = 0 := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  exact m.pair_eval_disjoint h k d

lemma Tensor.dist_sq {x' y' : X} (t : m.Tensor) (d : Disjoint I J)
    (hx : m.Ch I x) (hx' : m.Ch I x') (hy : m.Ch J y) (hy' : m.Ch J y') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨_,h₁,rfl⟩ := hx
  obtain ⟨_,h₂,rfl⟩ := hx'
  obtain ⟨_,h₃,rfl⟩ := hy
  obtain ⟨_,h₄,rfl⟩ := hy'
  exact t d h₁ h₂ h₃ h₄

end Meter
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Chamber ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂ S.normalized x y fun _ _ => S.indep h (hx _) (hy _)

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd, add_mul]

lemma rotates_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle, S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_comm, (S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x', pair_comm y', (S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle, S.pair_eq h hx hy', S.pair_eq h.symm hy hx']
  ring

/-- Centering on one side kills the mixed terms. -/
lemma pair_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' := by
  rw [S.pair_rect h hx hy hx' hy', hx0, hy0]
  ring

/-- Squared distances add if the two flags in the first block have the same mean.
No hypothesis on the means of the second block. -/
lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

/-- Combine two classical families supported on disjoint blocks. -/
lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  let Z := {z | ∃ x ∈ X, S.On A x ∧ ∃ y ∈ Y, S.On B y ∧ cadd x y = z}
  suffices ConeFlat Z by
    obtain ⟨T, incl, hT⟩ := this.exists_max
    exact ⟨T, hT,
      fun x fx hx => incl ⟨x, fx, hx, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩,
      fun y fy hy => incl ⟨0, hX.zero_mem, S.on_zero A, y, fy, hy, zero_cadd _⟩⟩
  constructor
  · exact ⟨0, hX.zero_mem, S.on_zero A, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩
  · rintro _ ⟨x, fx, hx, y, fy, hy, rfl⟩ t
    rw [dil_cadd]
    exact ⟨_, hX.dil_mem fx t, hx.dil _, _, hY.dil_mem fy t, hy.dil _, rfl⟩
  · rintro _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_, hX.cadd_mem fx fx', hx.cadd hx', _, hY.cadd_mem fy fy', hy.cadd hy', rfl⟩
  · rintro _ _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
      ⟨u, fu, hu, v, fv, hv, rfl⟩
    rw [S.interchange h hx hy hx' hy', S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv, S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu, hY.linear fy fy' fv, len_cadd, len_cadd]
    ring

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Cover ===
/-!
## The auxiliary game and comparison to the input moment

Replace hypotheses by one dominating flag. The resulting value both
bounds the original game and is bounded by the given exponential moment.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real MeasureTheory

lemma tent_fubini (p : Param) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y)
    (h : Integrable (fun ω => exp (y ω - x ω)) μ) :
    Integrable (fun z => ∫ ω, tent p (x ω) (y ω) z ∂μ) ∧
    (∫ z, ∫ ω, tent p (x ω) (y ω) z ∂μ) = ∫ ω, exp (y ω - x ω) ∂μ := by
  have ht : Integrable (fun z : ℝ × Ω => tent p (x z.2) (y z.2) z.1) (volume.prod μ) := by
    refine (integrable_prod_iff' ?_).mpr ⟨.of_forall (fun ω => integrable_tent p (x ω) (y ω)), ?_⟩
    · unfold tent
      exact ((Real.continuous_exp.measurable.comp ((measurable_fst.sub (hx.comp measurable_snd)).div_const _)).min
        (Real.continuous_exp.measurable.comp (((hy.comp measurable_snd).sub measurable_fst).div_const _))).aestronglyMeasurable
    · simp only [Real.norm_of_nonneg (tent_nn ..), integral_tent]
      exact h
  refine ⟨ht.integral_prod_left, (integral_integral_swap (f := fun z ω => tent p (x ω) (y ω) z) ht).trans ?_⟩
  simp_rw [integral_tent]

/-- The scalar switch score is this weighted chord. -/
def mix (p : Param) {X : Type*} [Flags X] (x y : X) : X :=
  cadd (dil (ρ p) y) (dil (θ p) x)

section
variable (p : Param) {X : Type*} [Flags X] {S : Set X} {x y : X}

lemma mix_mem (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : mix p x y ∈ S :=
  hs.flat.cadd_mem (hs.flat.dil_mem hy _) (hs.flat.dil_mem hx _)

lemma mix_ae (hs : MaxFlat S) {μ} (m : ScoreLaw S μ) (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (mix p x y) = ρ p * ω y + θ p * ω x := by
  filter_upwards [m.ae_cadd (hs.flat.dil_mem hy (ρ p)) (hs.flat.dil_mem hx (θ p)),
    m.ae_dil hy (ρ_pos p).le, m.ae_dil hx (θ_pos p).le] with ω h₁ h₂ h₃
  rw [mix, h₁, h₂, h₃]

end

namespace Lab

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]

/-- Root unchanged; all outgoing flags dominate the previous outgoing flags. -/
structure Covers (Y X : Lab p ι L) : Prop where
  root : Y.x none = X.x none
  dom (i j : ι) : X.x (some i) ≤ Y.x (some j)

variable [Fintype ι] {X Y : Lab p ι L}

lemma Covers.a (h : Y.Covers X) : Y.game.a = X.game.a := by
  rw [game_a, game_a, μ, μ, h.root]

variable [Nonempty ι]

lemma Covers.b (h : Y.Covers X) (i : ι) (I : Seg L) :
    I.d (X.μ (some i)) ≤ I.d Y.game.b := by
  rw [d_b]
  exact le_avg (fun j => d_mass_mono (α_pos p i).le (X.cap _) (Y.cap _) (h.dom i j) I)

lemma Covers.value (h : Y.Covers X) (I : Seg L) : X.game.value I ≤ Y.game.value I := by
  refine X.game.value_mono I Y.game (fun J => by rw [h.a]) (fun J => ?_)
  rw [d_b]
  exact avg_le_const fun i => h.b i J

lemma Covers.guess (h : Y.Covers X) {I J : Seg L} {s : ℝ}
    (b : X.game.Band I s 0) (hJ : J ≤ I) (i : ι) :
    J.d (X.μ (some i)) / N ι ≤ Y.game.value J / N ι ^ θ p +
      (X.game.obj 0 J.fst - X.game.obj 0 I.fst) :=
  b.guess (N_pos ι) _ (fun K => (div_le_iff₀' (N_pos ι)).mpr (X.d_le_b i K))
    h.a (h.b i) hJ

omit [Fintype ι] [Nonempty ι] in
lemma value_le_moment (g : Game p L) (x y : F L) (cx : Capped x) (cy : Capped y)
    (ha : g.a = mass (-(1 / ρ p)) x) (hb : g.b = mass (1 / θ p) y) :
    g.value ⊤ ≤ ∫ t, exp t ∂displ x y := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have := m.finite
  have hd : displ x y = μ.map (fun ω => ω y - ω x) := by simp [m.map_diff hx hy]
  rw [hd, integral_map (by fun_prop) (by fun_prop)]
  have ex : Measurable (fun ω : F L → ℝ => ω x) := by fun_prop
  have ey : Measurable (fun ω : F L → ℝ => ω y) := by fun_prop
  obtain ⟨hi,he⟩ := tent_fubini p μ ex ey
    (m.int_two hs hx hy cx cy (f := fun s t => exp (t-s)) (by fun_prop))
  rw [← he]
  refine integral_mono (g.risk_int _) hi (fun z => ?_)
  let U : L := cut (mix p x y) z
  have hm := mix_mem p hs hx hy
  have hu : indic U ∈ S := hs.cut_mem hm z
  have ht : indic (⊤ : L) ∈ S := hs.patch.top_mem
  have na : -(1 / ρ p) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (ρ_pos p).ne')
  have nb : 1 / θ p ≠ 0 := one_div_ne_zero (θ_pos p).ne'
  refine (g.risk_le_cost ⊤ z (Seg.mem_top U)).trans (le_of_eq ?_)
  rw [Game.cost, Seg.top_fst, Seg.top_snd, ha, hb, mass_bot, sub_zero,
      mass_eq hs m hx cx hu na, mass_eq hs m hy cy ht nb, mass_eq hs m hy cy hu nb,
      ← integral_sub (int_mass hs m hy cy ht _) (int_mass hs m hy cy hu _),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int_mass hs m hx cx hu _).const_mul _)]
  swap
  · exact ((int_mass hs m hy cy ht (1 / θ p)).sub
      (int_mass hs m hy cy hu (1 / θ p))).const_mul _
  refine integral_congr_ae ?_
  filter_upwards [mix_ae p hs m hx hy, m.ae_ind_cut hs hm z, m.ae_anchor 1] with ω e h t
  rw [e] at h
  change ω (indic U) = _ at h
  rw [show indic (⊤ : L) = anchor 1 from ind_top, t, h]
  split
  · rename_i hz
    rw [tent_left p hz, one_mul, one_mul, sub_self, mul_zero, add_zero, ← exp_add]
    apply congrArg exp
    generalize ρ p = r; generalize θ p = s; ring
  · rename_i hz
    have htr : tent p (ω x) (ω y) z = exp ((ω y - z) / θ p) :=
      tent_right p (le_of_not_ge hz)
    rw [htr, zero_mul, zero_mul, mul_zero, zero_add,
        sub_zero, one_mul, ← exp_add]
    apply congrArg exp
    generalize ρ p = r; generalize θ p = s; ring

lemma exists_cover (X : Lab p ι L) (y : F L) (hy : ∀ i, X.x (some i) ≤ y) (cy : Capped y) :
    ∃ Y : Lab p ι L, Y.Covers X ∧ Y.game.value ⊤ ≤ ∫ t, exp t ∂displ (X.x none) y := by
  let Y : Lab p ι L := {
    x := fun
      | none => X.x none
      | some _ => y
    cap := fun
      | none => X.cap none
      | some _ => cy }
  refine ⟨Y, ⟨rfl, fun i _ => hy i⟩, value_le_moment _ _ _ (X.cap _) cy rfl ?_⟩
  ext U
  rw [game_b]
  simp [μ, Y]

end Lab
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Cover ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Reading ===
/-!
# Reading flags of balanced readings
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {g : Gate} {S : Finset ℕ} {I : Set ℕ}

lemma Reg.presents (q : Reg α) (e : ∀ x, r (g x) = q x) : Presents r g q.bits :=
  fun _ _ => by rw [e, e, q.eq_iff]

lemma Balanced.reading_spec (h : Balanced r) :
    ∃ g S, Presents r g S ∧ reading r = ⟨g, ones S⟩ ∧
      ∀ I, DependsOn r I → (reading r).On I := by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩ := e.choose_spec.choose_spec
    exact ⟨_, _, hp, rfl, ho⟩
  next e =>
    exfalso
    obtain ⟨B, hB, hmin⟩ := h.isLocal.minimal
    obtain ⟨q,hq⟩ := h.exists_reg hB
    obtain ⟨g, hg, p⟩ := h.exists_gate_on q.balanced hB (q.dep.mono hq)
    exact e ⟨g, q.bits, q.presents p, fun I hi => Chamber.On.mono
      ⟨hg, by simpa using hq⟩ (hmin I hi)⟩

lemma Balanced.reading_on (h : Balanced r) (d : DependsOn r I) : (reading r).On I := by
  obtain ⟨_,_,_,_,p⟩ := h.reading_spec
  exact p _ d

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma ch_read (h : Balanced r) (d : DependsOn r I) : m.Ch I (m.read r) :=
  m.ch_eval (h.reading_on d)

lemma read_eq (h : Balanced r) (p : Presents r g S) :
    m.read r = m.act g (m.dial (ones S)) := by
  obtain ⟨k,T,q,e,-⟩ := h.reading_spec
  have a : m.act (g⁻¹ * k) (m.dial (ones T)) = m.dial (ones S) := by
    apply m.pos
    intro x y
    rw [q, p]
    simp
  rw [read, e, ← a, act, ← gateAct_mul, mul_inv_cancel_left]
  rfl

lemma act_read (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.read r) = m.read s := by
  obtain ⟨k,T,p,-⟩ := hr.reading_spec
  have q : Presents s (g * k) T := fun x y => (p x y).trans (h ..)
  rw [m.read_eq hr p, m.read_eq hs q]
  exact (gateAct_mul ..).symm

lemma read_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.read r = m.read s :=
  (gateAct_one ..).symm.trans (m.act_read 1 hr hs h)

lemma read_equiv (h : Balanced r) (e : α ≃ β) :
    m.read (fun w => e (r w)) = m.read r :=
  m.read_congr (h.equiv e) h fun _ _ => e.injective.eq_iff

lemma read_gate (h : Balanced r) (g : Gate) :
    m.read (fun w => r (g w)) = m.act g⁻¹ (m.read r) :=
  (m.act_read g⁻¹ h (h.gate g) (by simp)).symm

lemma act_read_eq (h : Balanced r) (g : Gate) :
    m.act g (m.read r) = m.read (fun w => r (g⁻¹ w)) :=
  m.act_read g h (h.gate _) (by simp)

lemma read_reg (q : Reg α) : m.read q = m.dial (ones q.bits) :=
  (m.read_eq q.balanced (g := 1) (q.presents (fun _ => rfl))).trans (gateAct_one ..)

lemma exists_read_reg (h : Balanced r) :
    ∃ g : Gate, ∃ q : Reg α, m.read r = m.act g (m.dial (ones q.bits)) := by
  obtain ⟨q,-⟩ := h.exists_reg (dependsOn_univ _)
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  exact ⟨g,q,m.read_eq h (q.presents hg)⟩

@[simp] lemma len_read (r : TapeBits → α) : len (m.read r) = 0 :=
  m.len_eval _

lemma size_read_sq (h : Balanced r) :
    size (m.read r) ^ 2 = rate X * Real.log (Nat.card α) := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, size_gateAct, m.size_dial_sq, q.variance]

lemma law_read (h : Balanced r) :
    displ 0 (m.read r) =
      ENNReal.ofReal (rate X) • gaussianReal 0 (Real.log (Nat.card α)).toNNReal := by
  obtain ⟨_,q,e⟩ := m.exists_read_reg h
  rw [e, marginal_gateAct, m.dial_law, q.variance]

lemma read_subsingleton [Subsingleton α] (r : TapeBits → α) : m.read r = 0 := by
  have h := balanced_subsingleton r
  have hc : Nat.card α = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, h.nonempty⟩
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← size, m.size_read_sq h, hc]
  simp

lemma read_rename (h : Balanced r) (e : ℕ ↪ ℕ) :
    m.read (fun w => r (w ∘ e)) = m.eval ((reading r).rename e) := by
  obtain ⟨k,S,p,eq,-⟩ := h.reading_spec
  have q : Presents (fun w => r (w ∘ e)) (Gate.rename e k) (S.map e) := by
    intro x y
    have comp (w) : Gate.rename e k w ∘ e = k (w ∘ e) := funext fun _ =>
      Gate.rename_eval ..
    dsimp only
    rw [comp, comp, ← p, Finset.coe_map]
    exact ⟨fun hx i hi => hx _ ⟨i,hi,rfl⟩, fun hx _ ⟨i,hi,e⟩ => e ▸ hx i hi⟩
  rw [m.read_eq (h.rename e) q, eq, eval, Chamber.gate_rename, Chamber.vec_rename]
  dsimp only
  rw [embDomain_ones]

lemma dist_read_rename (hr : Balanced r) (hs : Balanced s) (e : ℕ ↪ ℕ) :
    dist (m.read (fun w => r (w ∘ e))) (m.read (fun w => s (w ∘ e))) =
      dist (m.read r) (m.read s) := by
  rw [m.read_rename hr, m.read_rename hs, m.dist_eval_rename]
  rfl

lemma read_prod (h : Balanced (fun w => (r w, s w))) :
    m.read (fun w => (r w, s w)) = cadd (m.read r) (m.read s) := by
  obtain ⟨q,-⟩ := h.fst.exists_reg (dependsOn_univ _)
  obtain ⟨p,d⟩ := h.snd.exists_reg_fresh q.bits
  obtain ⟨g,hg⟩ := h.exists_gate (q.prod p d.symm).balanced
  have r' : ∀ w, r (g w) = q w := fun w => congrArg Prod.fst (hg w)
  have s' : ∀ w, s (g w) = p w := fun w => congrArg Prod.snd (hg w)
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  rw [m.read_eq h ((q.prod p d.symm).presents hg), m.read_eq hr (q.presents r'),
    m.read_eq hs (p.presents s'), Reg.prod_bits, ones_union d.symm,
    m.dial_add]
  exact gateAct_cadd ..

lemma pair_read_zero (h : Balanced (fun w => (r w, s w))) :
    pair (m.read r) (m.read s) = 0 := by
  have hr : Balanced r := h.fst
  have hs : Balanced s := h.snd
  have e := m.size_read_sq h
  rw [m.read_prod h, size_sq_cadd, m.size_read_sq hr, m.size_read_sq hs,
    Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr hs.card_pos.ne')] at e
  linarith

lemma pair_read (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.read r) (m.read s) = rate X * Real.log (Nat.card β) := by
  obtain ⟨e,he⟩ := hr.eq_of_finer hs h
  let t := fun w => (e (r w)).2
  have eq : (fun w => e (r w)) = (fun w => (s w, t w)) :=
    funext fun w => Prod.ext (he w) rfl
  have k : Balanced (fun w => (s w, t w)) := eq ▸ hr.equiv e
  rw [← m.read_equiv hr e, eq, m.read_prod k, pair_cadd_left, m.pair_read_zero k,
    m.size_read_sq hs, add_zero]

lemma dist_read_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.read r) (m.read s) ^ 2 =
      rate X * (Real.log (Nat.card α) - Real.log (Nat.card β)) := by
  rw [dist_sq_eq, m.pair_read hr hs h, m.size_read_sq hr, m.size_read_sq hs]
  ring

end Meter
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Reading ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep ===
/-!
# Score independence across blocks

In a maximal flat, the sigma field generated by scores of flags on a fixed
block is independent of the sigma field from a disjoint block. The `ScoreLaw`
interface gives this readily on generating pi systems.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.BlockSystem

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory MeasurableSpace ProbabilityTheory

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma probability {X : Set (F L)} {μ} (law : ScoreLaw X μ) :
    IsProbabilityMeasure μ := by
  have := law.finite
  have : μ.real Set.univ = 1 := by rw [law.mass, S.normalized, mul_one]
  exact ⟨by simpa using congrArg ENNReal.ofReal this⟩

/-- Sigma field of scores in the flat `X` supported on `A`. -/
def info (X : Set (F L)) (A : Set ℕ) : MeasurableSpace (F L → ℝ) :=
  ⨆ x ∈ X, ⨆ (_ : S.On A x), MeasurableSpace.comap (fun ω => ω x) inferInstance

variable {X : Set (F L)} {A B : Set ℕ}

lemma measurable_score {x : F L} (xf : x ∈ X) (xa : S.On A x) :
    Measurable[S.info X A] (fun ω => ω x) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le x (le_iSup_of_le xf (le_iSup_of_le xa le_rfl))

lemma info_le : S.info X A ≤ (inferInstance : MeasurableSpace (F L → ℝ)) := by
  refine iSup_le fun x => iSup_le fun _ => iSup_le fun _ => ?_
  exact (measurable_pi_apply x).comap_le

lemma indep_info {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B) :
    Indep (S.info X A) (S.info X B) μ := by
  let := S.probability law
  let E (C : Set ℕ) : Set (Set (F L → ℝ)) :=
    {R | MeasurableSet R ∧ ∃ U : Obj (F L),
      ind U ∈ X ∧ U ∈ S.lattice C ∧ seen U =ᵐ[μ] R}
  have piSys (C) : IsPiSystem (E C) := by
    rintro R ⟨mR, U, fu, cu, e⟩ R' ⟨mR', U', fu', cu', e'⟩ _
    exact ⟨mR.inter mR', U ⊓ U', hX.patch.inf_mem fu fu', (S.lattice C).inf_mem cu cu',
      (law.seen_inf fu fu').trans (e.inter e')⟩
  have le (C) : S.info X C ≤ generateFrom (E C) := by
    refine iSup_le fun x => iSup_le fun xf => iSup_le fun xc => ?_
    rw [← measurable_iff_comap_le]
    apply measurable_of_Ici
    intro t
    refine GenerateMeasurable.basic _ ?_
    exact ⟨(measurable_pi_apply x) measurableSet_Ici, cut x t,
      hX.cut_mem xf t, xc t, law.seen_cut xf t⟩
  refine indep_of_indep_of_le ?_ (le A) (le B)
  apply IndepSets.indep' (fun _ (e : _ ∧ _) => e.1) (fun _ (e : _ ∧ _) => e.1) (piSys A) (piSys B)
  rw [IndepSets_iff]
  rintro R T ⟨-, U, fu, au, e⟩ ⟨-, V, fv, bv, e'⟩
  rw [← measure_congr e, ← measure_congr e',
    ← measure_congr ((law.seen_inf fu fv).trans (e.inter e'))]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp
  rw [ENNReal.toReal_mul]
  change μ.real _ = μ.real _ * μ.real _
  rw [law.measure_seen (hX.patch.inf_mem fu fv), law.measure_seen fu,
    law.measure_seen fv, S.indep h au bv, one_mul, one_mul, one_mul]

lemma indepFun {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : (F L → ℝ) → α} {g : (F L → ℝ) → β}
    (hf : Measurable[S.info X A] f) (hg : Measurable[S.info X B] g) :
    IndepFun f g μ :=
  indep_of_indep_of_le (S.indep_info hX law h) hf.comap_le hg.comap_le

lemma indepFun_pair {μ} (hX : MaxFlat X) (law : ScoreLaw X μ) (h : Disjoint A B)
    {x x' y y' : F L}
    (xf : x ∈ X) (xf' : x' ∈ X) (yf : y ∈ X) (yf' : y' ∈ X)
    (xa : S.On A x) (xa' : S.On A x') (yb : S.On B y) (yb' : S.On B y') :
    IndepFun (fun ω => (ω x, ω x')) (fun ω => (ω y, ω y')) μ :=
  S.indepFun hX law h
    ((S.measurable_score xf xa).prodMk (S.measurable_score xf' xa'))
    ((S.measurable_score yf yb).prodMk (S.measurable_score yf' yb'))

lemma displ_add (h : Disjoint A B) {x x' y y' : F L}
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    displ (cadd x y) (cadd x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨Z, z, xf, yf, xf', yf'⟩ := S.flat_rect h hx hy hx' hy'
  obtain ⟨μ, law⟩ := z.scores
  have := law.finite
  have mp {a b} (af : a ∈ Z) (bf : b ∈ Z) :
      μ.map (fun ω => ω b - ω a) = displ a b := by simpa using law.map_diff af bf
  have k : IndepFun (fun ω => ω x' - ω x) (fun ω => ω y' - ω y) μ :=
    S.indepFun z law h
      ((S.measurable_score xf' hx').sub (S.measurable_score xf hx))
      ((S.measurable_score yf' hy').sub (S.measurable_score yf hy))
  rw [← mp (z.flat.cadd_mem xf yf) (z.flat.cadd_mem xf' yf'),
    ← mp xf xf', ← mp yf yf', ← k.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [law.ae_cadd xf yf, law.ae_cadd xf' yf'] with ω e e'
  rw [Pi.add_apply, e, e']
  ring

end OAI.NumberTheory.ShaFiniteness.BlockSystem
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Change ===
/-!
## Changes of normalization and adding a probe
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Lab
open OAI.NumberTheory.HeckeWeil.AR Real

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

/-- Add a probe. -/
def kick (t : ℝ) (P : Lab p ι L) : Lab p ι L where
  x l := cadd (X.x l) (dil t (P.x l))
  cap l := (X.cap l).cadd ((P.cap l).dil _)

/-- Change normalization by score shifts. -/
def move (r c : ℝ) : Lab p ι L where
  x l := shift (X.x l) (log c / α p l - r)
  cap l := (X.cap l).shift _

lemma move_kick (t : ℝ) (P : Lab p ι L) (r c : ℝ) :
    (X.move r c).kick t P = (X.kick t P).move r c := by
  cases X; cases P; simp only [move, kick]; congr; funext l
  exact cadd_shift_left ..

variable {X} {P Y : Lab p ι L} {D D' : CompleteSublattice L}

lemma Supported.mono (h : X.Supported D) (hD : D ≤ D') : X.Supported D' :=
  fun l => (h l).mono hD

lemma Supported.kick (h : X.Supported D) (hP : P.Supported D) (t : ℝ) :
    (X.kick t P).Supported D :=
  fun l => (h l).cadd ((hP l).dil _)

lemma Supported.move (h : X.Supported D) (r c : ℝ) : (X.move r c).Supported D :=
  fun l => (h l).shift _

lemma Covers.move (h : Y.Covers X) (r c : ℝ) : (Y.move r c).Covers (X.move r c) where
  root := congrArg (fun z => shift z _) h.root
  dom i j := shift_mono _ (h.dom i j)

variable (X) [Fintype ι]

lemma rebase (r : ℝ) {c : ℝ} (hc : 0 < c) :
    X.game.Rebase (X.move r c).game r c := by
  have e (l) (I : Seg L) :
      I.d ((X.move r c).μ l) = c * exp (-r * α p l) * I.d (X.μ l) := by
    unfold μ move
    rw [d_mass_shift _ (X.cap l),
      show α p l * (log c / α p l - r) = log c + -r * α p l by
        rw [mul_sub, mul_div_cancel₀ _ (α_ne p l)]; ring,
      exp_add, exp_log hc]
  refine ⟨hc, fun I => ?_, fun I => ?_⟩
  · rw [game_a, game_a, e]
    simp [div_eq_mul_inv]
  · rw [d_b, d_b, Finset.mul_expect]
    simp [e, div_eq_mul_inv]

lemma near_kick {t M : ℝ} (ht : 0 ≤ t) (h : ∀ l, InCap (-M) M (P.x l)) :
    X.game.Near (X.kick t P).game (t * M) := by
  refine near _ _ _ (fun l => ?_) (fun l => ?_)
  · rw [← cadd_anchor, ← mul_neg]
    exact cadd_mono le_rfl ((h l).dil ht).1
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl ((h l).dil ht).2

end OAI.NumberTheory.ShaFiniteness.Thermal.Lab
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Change ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rare.Bridge ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] (m : Meter X)
variable {P R C : Type*} {x y : TapeBits → P} {r : TapeBits → R} {c : TapeBits → C}

private lemma recoded (q : Reg P) (g : Gate) (e : ∀ w, x (g w) = q w) :
    m.read x = gateAct m.action g (m.dial (ones q.bits)) := by
  have e' : x = fun w => q (g⁻¹ w) := funext fun w => by rw [← e]; simp
  exact m.read_eq (e'.symm ▸ q.balanced.gate g⁻¹) (q.presents e)

/-- Recover from two enriched readings. -/
lemma dist_payload (h : Balanced (fun w => (x w, r w, c w)))
    (p : Equiv.Perm (P × R × C))
    (ep : ∀ w, (y w, r w, c w) = p (x w, r w, c w)) :
    dist (m.read x) (m.read y) ≤
      dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) +
      dist (m.read (fun w => (x w, c w))) (m.read (fun w => (y w, c w))) := by
  obtain ⟨b,-⟩ := h.snd.fst.exists_reg_fresh ∅
  obtain ⟨d,hdb⟩ := h.snd.snd.exists_reg_fresh b.bits
  obtain ⟨a,ha⟩ := h.fst.exists_reg_fresh (b.bits ∪ d.bits)
  obtain ⟨hb,hd⟩ := Finset.disjoint_union_right.mp ha
  let q := a.prod (b.prod d hdb.symm) ha
  let z := m.dial (-ones q.bits)
  have recover (v : TapeBits → P) (g : Gate)
      (e : ∀ w, (v (g w), r (g w), c (g w)) = q w) :
      m.read v = cadd
        (cadd (m.read (fun w => (v w, r w))) (m.read (fun w => (v w, c w))))
        (gateAct m.action g z) := by
    rw [recoded m a g (fun w => congrArg Prod.fst (e w)),
      recoded m (a.prod b hb) g (fun w => congrArg (fun t => (t.1, t.2.1)) (e w)),
      recoded m (a.prod d hd) g (fun w => congrArg (fun t => (t.1, t.2.2)) (e w)),
      ← gateAct_cadd, ← gateAct_cadd]
    have hq : q.bits = a.bits ∪ (b.bits ∪ d.bits) := by
      dsimp only [q]
      exact (Reg.prod_bits a (b.prod d hdb.symm) _).trans (congrArg (a.bits ∪ ·) (Reg.prod_bits b d hdb.symm))
    simp only [z, ← m.dial_add]
    rw [hq, Reg.prod_bits, Reg.prod_bits, ones_union ha, ones_union hb, ones_union hd, ones_union hdb.symm]
    apply congrArg
    apply congrArg
    abel
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  let k := q.gate p.symm
  have hy (w) : (y ((g*k) w), r ((g*k) w), c ((g*k) w)) = q w := by
    rw [ep, Gate.mul_apply, hg (k w)]
    simp [k]
  have hz : gateAct m.action k z = z := by
    apply m.neg
    intro x y
    unfold Agree
    refine forall₂_congr fun i hi => ?_
    rw [(q.gate_on _).out _ hi, (q.gate_on _).out _ hi]
  rw [recover _ _ hg, recover _ _ hy, gateAct_mul, hz]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact dist_cadd_le ..

lemma dist_involution (hx : Balanced x) (hy : Balanced y)
    (f : P → P) (i : Function.Involutive f) (n : ∀ a, a ≠ f a)
    (h : ∀ w, y w = x w ∨ y w = f (x w)) :
    dist (m.read x) (m.read y) ≤ 2 * √(rate X) := by
  let q a := ({a, f a} : Set P)
  let p a : Set.range q := ⟨q a, a, rfl⟩
  have fp a : p (f a) = p a := by simp [p, q, i a, Set.pair_comm]
  have card (s : Set.range q) : Nat.card {a // p a = s} = 2 := by
    obtain ⟨_,b,rfl⟩ := s
    have e : {a | p a = p b} = {b, f b} := by
      ext a
      constructor
      · intro (eq : p a = p b)
        show a ∈ (p b).val
        rw [← eq]
        exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact Eq.refl _
        · exact fp b
    change Nat.card ↥{a | p a = p b} = 2
    rw [e]
    simp [n]
  have est {z} (hz : Balanced z) :
      dist (m.read z) (m.read (fun w => p (z w))) ≤ √(rate X) := by
    have hp := hz.map p (by simp [card])
    apply Real.le_sqrt_of_sq_le
    rw [m.dist_read_sq hz hp (fun _ _ => congrArg p),
      ← hz.fiber_card hp (p (z default)), card, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hp.card_pos.ne'), add_sub_cancel_right]
    exact mul_le_of_le_one_right rate_nonneg
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add (est hx) ?_)
  have e : (fun w => p (x w)) = (fun w => p (y w)) := by
    funext w
    rcases h w with e|e <;> simp [e, fp]
  rw [dist_comm, e]
  exact est hy

end OAI.NumberTheory.ShaFiniteness.Rare
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rare.Bridge ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rare.Marker ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

private lemma pow_est {n m : ℕ} (h : 2 * n ≤ m) :
    (m + 1) ^ n ≤ 2 * m ^ n := by
  have h' : (2:ℝ) * n ≤ m := by exact_mod_cast h
  have p : 0 < (m:ℝ) + 1 := by positivity
  have e : 1 + (-1) / ((m:ℝ) + 1) = m / ((m:ℝ) + 1) := by field_simp; ring
  have k : (1:ℝ) / 2 ≤ (1 + (-1) / ((m:ℝ) + 1)) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ p).mpr (by linarith)) n)
    field_simp
    linarith
  rw [e, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos p _), one_mul, mul_comm] at k
  exact_mod_cast k

variable {n : ℕ} {A : Type*}

private lemma embed [Finite A] (h : 2 * n ≤ Nat.card A) :
    Nonempty ({x : Fin n → Option A // ¬ ∀ i, x i ≠ none} ↪ (Fin n → A)) := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl, Nat.sub_le_iff_le_add]
  calc
    _ ≤ Fintype.card (Fin n → A) + Fintype.card (Fin n → A) := by
      rw [← two_mul, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_option, Fintype.card_fin]
      exact pow_est h
    _ ≤ _ := by
      refine Nat.add_le_add_left (Fintype.card_le_of_injective
        (fun x => ⟨fun i => some (x i), fun _ => Option.some_ne_none _⟩) ?_) _
      intro x y e
      exact funext fun i => Option.some.inj (congrFun (congrArg Subtype.val e) i)

/-- Pack a difference signal D on a square, occurring only at doubly
marked letters, so that on the nonzero locus it becomes both row-readable
and column-readable after permutation. -/
lemma packing [Finite A] (a : A) (h : 2 * n ≤ Nat.card A)
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ x i, D x i = true → x.1 i = a ∧ x.2 i = a) :
    ∃ p : Equiv.Perm ((Fin n → A) × (Fin n → A)),
    ∃ g : (Fin n → A) → Fin n → Bool,
      ∀ x, D x ≠ (fun _ => false) → g (p x).1 = D x ∧ g (p x).2 = D x := by
  obtain ⟨e⟩ := embed h
  let S := {x // D x ≠ fun _ => false}
  let T := {x : Fin n → Option A // ¬ ∀ i, x i ≠ none}
  let c (x : S) (r : Fin n → A) : T :=
    ⟨fun i => if D x.val i then none else some (r i),
      fun k => x.property (funext fun i => by simpa using k i)⟩
  let f (x : S) := (e (c x x.val.1), e (c x x.val.2))
  let b (t : T) (i) := (t.val i).getD a
  have inv (x : S) (r) (hr : ∀ i, D x.val i = true → r i = a) : b (c x r) = r := by
    funext i
    cases hi : D x.val i with
    | true => simp [b,c,hi,hr i hi]
    | false => simp [b,c,hi]
  have hf : Function.Injective f := by
    intro x y xy
    have h1 (x : S) := inv x x.val.1 (fun _ hi => (hd _ _ hi).1)
    have h2 (x : S) := inv x x.val.2 (fun _ hi => (hd _ _ hi).2)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 x, ← h1 y]
      exact congrArg b (e.injective (congrArg Prod.fst xy))
    · rw [← h2 x, ← h2 y]
      exact congrArg b (e.injective (congrArg Prod.snd xy))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  let g := Function.extend e (fun (t : T) i => (t.val i).isNone) (fun _ _ => false)
  have hg (x : S) (r) : g (e (c x r)) = D x.val := by
    unfold g
    rw [ e.injective.extend_apply]
    funext i
    cases hi : D x.val i <;> simp [c,hi]
  refine ⟨p,g,fun x hx => ?_⟩
  rw [show p x = f ⟨x,hx⟩ from hp ⟨x,hx⟩]
  exact ⟨hg ⟨x,hx⟩ _, hg ⟨x,hx⟩ _⟩

end OAI.NumberTheory.ShaFiniteness.Rare
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rare.Marker ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead ===
/-!
# Scaled readings
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

variable (u : Param)

def Param.ratio := (Real.sqrt u.h)⁻¹

lemma Param.ratio_pos : 0 < u.ratio := inv_pos.mpr (Real.sqrt_pos.mpr u.h_pos)

lemma Param.ratio_sq : u.ratio ^ 2 = u.h⁻¹ := by
  rw [Param.ratio, inv_pow, Real.sq_sqrt u.h_pos.le]

namespace Meter

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {X : Type*} [Flags X] (m : Meter X)

lemma size_dil_read_sq (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    size (dil c (m.read r)) ^ 2 = rate X * (c ^ 2 * Real.log (Nat.card α)) := by
  rw [size_dil hc, mul_pow, m.size_read_sq hr, mul_left_comm]

lemma law_dil_read (hr : Balanced r) {c : ℝ} (hc : 0 ≤ c) :
    displ 0 (dil c (m.read r)) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (c ^ 2 * Real.log (Nat.card α)).toNNReal := by
  obtain ⟨g, q, e⟩ := m.exists_read_reg hr
  rw [e, act, ← gateAct_dil, marginal_gateAct, ← m.dial_smul hc, m.dial_law,
    varianceBits_smul, q.variance]

/-- Normalized reading flag. -/
def f (m : Meter X) (u : Param) (r : TapeBits → α) : X :=
  dil u.ratio (m.read r)

lemma size_f_sq (hr : Balanced r) :
    size (m.f u r) ^ 2 = rate X * (Real.log (Nat.card α) / u.h) := by
  rw [f, m.size_dil_read_sq hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

lemma law_f (hr : Balanced r) :
    displ 0 (m.f u r) = ENNReal.ofReal (rate X) •
        gaussianReal 0 (Real.log (Nat.card α) / u.h).toNNReal := by
  rw [f, m.law_dil_read hr u.ratio_pos.le, u.ratio_sq, div_eq_inv_mul]

@[simp] lemma len_f (r : TapeBits → α) : len (m.f u r) = 0 := by
  simp [f, len_dil u.ratio_pos.le]

lemma dist_f (r : TapeBits → α) (s : TapeBits → β) :
    dist (m.f u r) (m.f u s) = u.ratio * dist (m.read r) (m.read s) := by
  rw [f, f, dist_dil u.ratio_pos.le]

lemma dist_f_sq (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    dist (m.f u r) (m.f u s) ^ 2 =
      rate X * ((Real.log (Nat.card α) - Real.log (Nat.card β)) / u.h) := by
  rw [dist_f, mul_pow, m.dist_read_sq hr hs h, u.ratio_sq]
  ring

lemma pair_f (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y → s x = s y) :
    pair (m.f u r) (m.f u s) =
      rate X * (Real.log (Nat.card β) / u.h) := by
  rw [f, f, pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le, m.pair_read hr hs h,
    ← mul_assoc, ← sq, u.ratio_sq]
  ring

lemma ch_f (hr : Balanced r) {I : Set ℕ} (d : DependsOn r I) : m.Ch I (m.f u r) :=
  (m.ch_read hr d).dil _

lemma f_congr (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s x = s y) : m.f u r = m.f u s :=
  congrArg _ (m.read_congr hr hs h)

lemma f_reg (q : Reg α) : m.f u q = dil u.ratio (m.dial (ones q.bits)) := by
  rw [f, m.read_reg]

lemma act_f (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    m.act g (m.f u r) = m.f u s := by
  rw [f, f, ← m.act_read g hr hs h, act, gateAct_dil]

lemma act_f_eq (hr : Balanced r) (g : Gate) :
    m.act g (m.f u r) = m.f u (fun w => r (g⁻¹ w)) :=
  m.act_f u g hr (hr.gate _) (by simp)

lemma f_prod (h : Balanced (fun w => (r w, s w))) :
    m.f u (fun w => (r w, s w)) = cadd (m.f u r) (m.f u s) := by
  rw [f, f, f, m.read_prod h, dil_cadd]

end Meter
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Stars ===
/-!
# Stars over a tensor model

In the edge proof we will use a family of stars, one per cell, whose points
are indexed by the small alphabet `Γ`. Pricing then gives a much bigger star.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

/-- Price a ray family, picking a cellwise endpoint according to each codeword. -/
def star (T : TensorModel s) (code : V → ι → p.Γ) (x : V → Option p.Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

/-- Single-register input to thermal packing; rays are already normalized.
`none` means the root. -/
structure Stars (T : TensorModel s) (p : Param) (ι : Type) where
  code : V → ι → p.Γ
  x : V → Option p.Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (star T code x none) (star T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

lemma cashLaw (T : TensorModel s) : CashLaw w Set.univ T.phi where
  pos := s.w_pos
  sum_one := s.w_sum
  sup_mem _ _ _ _ := trivial
  shift_mem _ _ _ := trivial
  mono _ _ _ _ := fun h => T.law.mono h
  cash {_} _ := T.law.cash _
  trace {_} _ := T.law.trace _

namespace Bnd
variable {r d d' : ℝ}

/-- The price preserves exponential bounds (via call prices). -/
lemma phi (T : TensorModel s) (hr : 0 < r)
    {x y : V → s.X} (h : ∀ v, Bnd (x v) (y v) r d) :
    Bnd (T.phi x) (T.phi y) r d := by
  have k := Bill.sum fun v => (h v).bill.scale (s.w_pos v).le
  rw [← Finset.sum_mul, s.w_sum, one_mul] at k
  refine (bill_iff hr).mpr (k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  have g := (cashLaw T).call_le (x := x) (y := y) (fun _ => trivial) (fun _ => trivial)
    (fun _ => r*u+d)
  rw [← Finset.sum_mul, s.w_sum, one_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {x y x' y' : s.X}

/-- Product rule for exponential bounds. -/
lemma add {A D : Set ℕ} (h : Bnd x y r d) (k : Bnd x' y' r d') (hd : Disjoint A D)
    (hx : T.block.On A x) (hy : T.block.On A y)
    (hx' : T.block.On D x') (hy' : T.block.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d') := by
  refine ⟨h.pos, ?_⟩
  rw [T.block.displ_add hd hx hx' hy hy', add_div]
  exact h.moment.conv k.moment

lemma act (h : Bnd x y r d) (g : Gate) : Bnd (s.meter.act g x) (s.meter.act g y) r d :=
  ⟨h.pos, by rw [displ_gateAct]; exact h.moment⟩

end Bnd

namespace Stars
variable (D : Stars T p ι)

abbrev ray := star T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, star, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

/-- Rounded rays for thermal packing. -/
def probe (l) := mesh p (D.ray l)

lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

lemma cap (l) : InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _

lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, star, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by
    have hδ := δ_le_div_pow p 2000 (by decide)
    have h6 : (6 : ℝ) ≤ p.P := by linarith only [P_ge_ten p]
    calc 2 * (1/p.P^2000 + 2 * δ p) ≤ 2 * (1/p.P^2000 + 2 * (1/p.P^2000)) := by gcongr
      _ = 6 / p.P^2000 := by ring
      _ ≤ 1 / p.P^1000 := c_div_P_pow p h6 (by decide)
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end Stars
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Stars ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
