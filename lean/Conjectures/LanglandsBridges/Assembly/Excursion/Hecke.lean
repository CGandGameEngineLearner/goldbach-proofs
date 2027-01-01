import Conjectures.LanglandsBridges.AssemblyInverseCosetFunctional
import Conjectures.LanglandsBridges.Assembly.Excursion.Cusp

namespace LiuRepair.Cosets
noncomputable section
open scoped Classical
open LiuPairCount

variable {G : Type} [Group G] (Γ K : Subgroup G) (k : Type) [Field k]

structure Pieces (K : Subgroup G) (a : G) where
  n : ℕ
  b : Fin n → G
  valid : Reps K a b

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Compact open level gives an actual finite enumeration of right translates. -/
theorem pieces_exist (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (a : G) :
    Nonempty (Pieces K a) := by
  let φ : G → G ⧸ K := fun z => QuotientGroup.mk (z * a)
  let S := φ '' (K : Set G)
  have := QuotientGroup.discreteTopology ho
  have hs : S.Finite :=
    (hc.image (show Continuous φ from QuotientGroup.continuous_mk.comp
      (continuous_id.mul continuous_const))).finite_of_discrete
  have := hs.fintype
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have h : ∀ i, ∃ z ∈ K, φ z = (e i).val := fun i => (e i).property
  choose z hz he using h
  refine ⟨⟨_, fun i => z i * a, ?_, ?_⟩⟩
  · intro t
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨φ u, u, hu, rfl⟩
      have hq : φ (z i) = φ u := (he i).trans (congrArg Subtype.val hi)
      exact ⟨i, by rw [← mul_assoc]; exact K.mul_mem (QuotientGroup.eq.mp hq) hv⟩
    · rintro ⟨i,hi⟩
      exact ⟨z i,hz i,_,hi,by dsimp; group⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← he, ← he]
    exact QuotientGroup.eq.mpr hij

def pieces (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (a : G) : Pieces K a :=
  Classical.choice (pieces_exist K ho hc a)
end

def tests (X : Type) : Submodule k (X → k) where
  carrier := {f | (Function.support f).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact (Set.Finite.union hf hg).subset (Function.support_add _ _)
  smul_mem' := by
    intro c f hf
    exact Set.Finite.subset hf (Function.support_const_smul_subset c f)

def pt {X : Type} (x : X) : tests k X :=
  ⟨fun y => if y = x then 1 else 0, by
    apply (Set.finite_singleton x).subset
    intro y hy
    exact Classical.byContradiction fun hn => hy (ite_eq_right hn)⟩

lemma split {X : Type} (h : tests k X) :
    h = ∑ x ∈ (show (Function.support h.val).Finite from h.property).toFinset, h.val x • pt k x := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp [pt, Function.mem_support]

variable {Γ K k}
def act {a : G} (p : Pieces K a) : Module.End k (Q Γ K → k) where
  toFun h x := ∑ i, h (cls Γ K (x.out * p.b i))
  map_add' h l := by ext; simp [Finset.sum_add_distrib]
  map_smul' c h := by ext; simp [Finset.mul_sum]

lemma pt_eval {a : G} (p : Pieces K a) (x y : Q Γ K) :
    act p (pt k x).val y = (Nat.card (Hit Γ K p.b y.out x.out) : k) := by
  change (∑ i, if cls Γ K (y.out * p.b i) = x then (1 : k) else 0) = _
  have hx : cls Γ K x.out = x := DoubleCoset.out_eq' x
  unfold Hit
  rw [hx, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

variable [CharZero k]

lemma mass_ne (hw : ∀ x, 0 < wt Γ K x) (x : Q Γ K) : (wt Γ K x : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr (hw x).ne'

def nxt {a : G} (p : Pieces K a) (x : Q Γ K) (i : Fin p.n) : Q Γ K :=
  cls Γ K (x.out * p.b i)

/-- Even without any support condition on the dual function, T δ_x is a finite sum
of point masses along the reverse correspondence with stabilizer multiplicities. -/
lemma delta_formula (hw : ∀ x, 0 < wt Γ K x) {a : G} (p : Pieces K a)
    (q : Pieces K a⁻¹) (x : Q Γ K) :
    act p (pt k x).val =
      ∑ i, ((wt Γ K (nxt q x i) : k) / wt Γ K x) • (pt k (nxt q x i)).val := by
  funext y
  rw [Finset.sum_apply, pt_eval]
  calc
    _ = ((wt Γ K y : k) / wt Γ K x) * act q (pt k y).val x := by
      rw [pt_eval, div_mul_eq_mul_div, eq_div_iff (mass_ne hw x), mul_comm (wt Γ K y : k)]
      exact_mod_cast balance Γ K p.valid q.valid y.out x.out
    _ = _ := by
      change _ * (∑ i, if nxt q x i = y then (1 : k) else 0) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : nxt q x i = y
      · simp [h, pt]
      · simp [pt, h, Ne.symm h]

def restrictAct (hw : ∀ x, 0 < wt Γ K x) {a : G} (p : Pieces K a)
    (q : Pieces K a⁻¹) : Module.End k (tests k (Q Γ K)) :=
  (act p).restrict (p := tests k (Q Γ K)) (q := tests k (Q Γ K)) (by
    intro f hf
    let h : tests k (Q Γ K) := ⟨f,hf⟩
    change act p h.val ∈ _
    rw [split k h]
    rw [Submodule.coe_sum,map_sum]
    apply Submodule.sum_mem
    intro x _
    rw [Submodule.coe_smul_of_tower, map_smul, delta_formula hw p q]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (pt k _).property)

def density (L : Module.Dual k (tests k (Q Γ K))) (x : Q Γ K) : k :=
  (wt Γ K x : k) * L (pt k x)

lemma density_ne (hw : ∀ x, 0 < wt Γ K x) {L : Module.Dual k (tests k (Q Γ K))}
    (hn : L ≠ 0) : density L ≠ 0 := by
  intro he
  apply hn
  ext h
  conv_lhs => rw [split k h]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro x _
  have hzero := (mul_eq_zero.mp (show (wt Γ K x : k) * L (pt k x) = 0 from congrFun he x)).resolve_left
    (mass_ne hw x)
  rw [map_smul,hzero,smul_zero]

lemma transpose_point (hw : ∀ x, 0 < wt Γ K x) {a : G} (p : Pieces K a)
    (q : Pieces K a⁻¹) (L : Module.Dual k (tests k (Q Γ K))) (x : Q Γ K) :
    L (restrictAct hw p q (pt k x)) = act q (density L) x / (wt Γ K x : k) := by
  have h : restrictAct hw p q (pt k x) =
      ∑ i, ((wt Γ K (nxt q x i) : k) / wt Γ K x) • pt k (nxt q x i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact delta_formula hw p q x
  rw [h,map_sum]
  change _ = (∑ i, density L (nxt q x i)) / _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,density]

#print axioms transpose_point
end
end LiuRepair.Cosets
