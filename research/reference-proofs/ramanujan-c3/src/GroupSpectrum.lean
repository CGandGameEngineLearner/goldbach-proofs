import LabelTuples
namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace LinearMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} (x : Fin n → G)

abbrev hull := Subgroup.closure (Set.range x)
abbrev action := linearRep (hull x).subtype

theorem leg_mem (u : LegExpr n) : LegExpr.read x u ∈ hull x := by
  induction u with
  | slot i => exact Subgroup.subset_closure (Set.mem_range_self i)
  | triple p q r a b c => exact (hull x).mul_mem ((hull x).mul_mem a ((hull x).inv_mem b)) c

theorem leg_surj (j : Fin n) (hj : x j = 1) (g : G) (hg : g ∈ hull x) :
    ∃ u : LegExpr n, LegExpr.read x u = g := by
  induction hg using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h;exact ⟨.slot i,rfl⟩
  | one => exact ⟨.slot j,hj⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨.triple u (.slot j) v,by simp [LegExpr.read,hj]⟩
  | inv a _ ha =>
    obtain ⟨u,rfl⟩ := ha
    exact ⟨.triple (.slot j) u (.slot j),by simp [LegExpr.read,hj]⟩

def rows : imageSpace (action x) →ₗ[ℂ] (LegExpr n → ℂ) :=
  LinearMap.pi (fun v => test (action x) (⟨LegExpr.read x v,leg_mem x v⟩ : hull x)⁻¹)

def gram (u v : LegExpr n) : ℂ :=
  trace ℂ V (LegExpr.read x u * (LegExpr.read x v)⁻¹).val.val

theorem rows_range (j : Fin n) (hj : x j = 1) :
    LinearMap.range (rows x) = Submodule.span ℂ (Set.range (gram x)) := by
  apply le_antisymm
  · rintro _ ⟨⟨X,hX⟩,rfl⟩
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨g,hg⟩,rfl⟩ := h
      obtain ⟨u,rfl⟩ := leg_surj x j hj g hg
      exact Submodule.subset_span (Set.mem_range_self u)
    | zero => exact (show rows x 0 ∈ Submodule.span ℂ (Set.range (gram x)) by simp)
    | add a b ha hb p q =>
      change rows x (⟨a,ha⟩ + ⟨b,hb⟩) ∈ _
      rw [map_add];exact Submodule.add_mem _ p q
    | smul c a ha p =>
      change rows x (c • ⟨a,ha⟩) ∈ _
      rw [map_smul];exact Submodule.smul_mem _ _ p
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact ⟨imagePoint (action x) ⟨_,leg_mem x u⟩,rfl⟩
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace LinearMap Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} (x : Fin n → G)

def traceRank := finrank ℂ (Submodule.span ℂ (Set.range (gram x)))

def spanRank := finrank ℂ (imageSpace (action x))

theorem rank_iff (j : Fin n) (hj : x j = 1) :
    spanRank x ≤ traceRank x ↔ Detects (action x) := by
  have h := LinearMap.finrank_range_add_finrank_ker (rows x)
  rw [rows_range x j hj] at h
  change traceRank x + finrank ℂ (ker (rows x)) = spanRank x at h
  constructor
  · intro le X hX
    have hz : ker (rows x) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    constructor
    · intro ht
      have e : (⟨X,hX⟩ : imageSpace (action x)) ∈ ker (rows x) :=
        LinearMap.mem_ker.mpr (funext fun v => ht _)
      rw [hz] at e
      exact congrArg Subtype.val (show (⟨X,hX⟩ : imageSpace (action x)) = 0 from e)
    rintro rfl _
    simp
  intro hd
  have hz : ker (rows x) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    change y = 0
    apply Subtype.ext
    apply (hd y.val y.property).mp
    rintro ⟨g,hg⟩
    obtain ⟨v,e⟩ := leg_surj x j hj g⁻¹ ((hull x).inv_mem hg)
    have eq : (⟨LegExpr.read x v,leg_mem x v⟩ : hull x)⁻¹ = ⟨g,hg⟩ :=
      Subtype.ext (by simp [e])
    rw [← eq]
    exact congrFun (LinearMap.mem_ker.mp hy) v
  rw [hz,finrank_bot,add_zero] at h
  exact h.ge

theorem gram_eq {y : Fin n → G} (h : ∀ f : invariantTuples G J n, f.val y = f.val x) :
    gram y = gram x := by
  funext u v
  let a : Fin 2 → LegExpr n := ![u,v]
  exact h (LegExpr.pull G J a (pairTrace G J))
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {G : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} (x : Fin n → G)

def ball : ℕ → Set G
  | 0 => {1}
  | k + 1 => ball k ∪ Set.image2 (· * ·) (Set.range x) (ball k)

theorem ball_finite (k : ℕ) : (ball x k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih => exact ih.union ((Set.finite_range x).image2 _ ih)

def stage (k : ℕ) := Submodule.span ℂ ((fun g : G => g.val.val) '' ball x k)

theorem stage_step (k : ℕ) : stage x k ≤ stage x (k+1) :=
  Submodule.span_mono (Set.image_mono (Set.subset_union_left))

theorem stage_le (k : ℕ) : stage x k ≤ imageSpace (action x) := by
  have sub : ball x k ⊆ hull x := by
    induction k with
    | zero => exact Set.singleton_subset_iff.mpr (hull x).one_mem
    | succ k ih =>
      rintro _ (h|⟨a,ha,b,hb,rfl⟩)
      · exact ih h
      exact (hull x).mul_mem (Subgroup.subset_closure ha) (ih hb)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact (imagePoint (action x) ⟨g,sub hg⟩).property

theorem stage_one (k : ℕ) : (1 : Module.End ℂ V) ∈ stage x k := by
  induction k with
  | zero => exact Submodule.subset_span ⟨1,Set.mem_singleton _,rfl⟩
  | succ k ih => exact stage_step x k ih

theorem left_step (k : ℕ) (i : Fin n) (X) (h : X ∈ stage x k) :
    (x i).val.val * X ∈ stage x (k+1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    exact Submodule.subset_span ⟨x i * g,Or.inr ⟨_,Set.mem_range_self i,_,hg,rfl⟩,rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add];exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm];exact Submodule.smul_mem _ _ ha

variable [Module.Finite ℂ V]
theorem stable_full (k : ℕ) (h : stage x (k+1) ≤ stage x k) :
    stage x k = imageSpace (action x) := by
  have stable (g : G) (hg : g ∈ hull x) :
      ∀ X ∈ stage x k, g.val.val * X ∈ stage x k := by
    induction hg using Subgroup.closure_induction with
    | mem _ h' => obtain ⟨i,rfl⟩ := h';exact fun X hx => h (left_step x k i X hx)
    | one => intro X hx;simpa using hx
    | mul a b _ _ ha hb =>
      intro X hx
      change a.val.val * b.val.val * X ∈ _
      rw [mul_assoc];exact ha _ (hb _ hx)
    | inv a _ ha =>
      let f : stage x k →ₗ[ℂ] stage x k := (LinearMap.mulLeft ℂ a.val.val).restrict ha
      have hi : Function.Injective f := fun _ _ e =>
        Subtype.ext (a.val.isUnit.mul_right_inj.mp (congrArg Subtype.val e))
      intro X hx
      obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨X,hx⟩
      have eq : a.val.val * y.val = X := congrArg Subtype.val hy
      rw [← eq,← mul_assoc,Subgroup.coe_inv,Units.inv_mul,one_mul]
      exact y.property
  apply le_antisymm (stage_le x k)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  have e := stable g hg 1 (stage_one x k)
  rw [mul_one] at e
  exact e

theorem stage_bound (k : ℕ) : stage x k = imageSpace (action x) ∨ k ≤ finrank ℂ (stage x k) := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    by_cases e : stage x (k+1) ≤ stage x k
    · exact Or.inl (le_antisymm (stage_le x _) ((stable_full x k e) ▸ stage_step x k))
    rcases ih with h|h
    · exact Or.inl (le_antisymm (stage_le x _) (h ▸ stage_step x k))
    exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt h
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (stage_step x k) e))))

theorem bounded : stage x (finrank ℂ (Module.End ℂ V)) = imageSpace (action x) := by
  rcases stage_bound x (finrank ℂ (Module.End ℂ V)) with h|h
  · exact h
  exact Submodule.eq_of_le_of_finrank_le (stage_le x _) ((Submodule.finrank_le _).trans h)
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} (x : Fin n → G)

abbrev short := ball x (finrank ℂ (Module.End ℂ V))
def finiteRows : imageSpace (action x) →ₗ[ℂ] (↥(short x) → ℂ) :=
  LinearMap.pi fun z => ((trace ℂ V).comp (mulRight ℂ z.val.val.val)).comp
    (imageSpace (action x)).subtype

def finiteGram (a b : ↥(short x)) : ℂ := trace ℂ V (a.val.val.val * b.val.val.val)

theorem gram_range : range (finiteRows x) = Submodule.span ℂ (Set.range (finiteGram x)) := by
  let U := imageSpace (action x)
  have eq : U = Submodule.span ℂ (Set.range fun z : ↥(short x) => z.val.val.val) := by
    rw [show U = stage x _ from (bounded x).symm]
    unfold stage
    rw [Set.image_eq_range]
  apply le_antisymm
  · rintro _ ⟨X,rfl⟩
    have u : X.val ∈ U := X.property
    rw [eq] at u
    let R : Module.End ℂ V →ₗ[ℂ] (↥(short x) → ℂ) :=
      LinearMap.pi fun z => (trace ℂ V).comp (mulRight ℂ z.val.val.val)
    have le : Submodule.span ℂ (Set.range fun z : ↥(short x) => z.val.val.val) ≤
        (Submodule.span ℂ (Set.range (finiteGram x))).comap R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self a)
    exact le u
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have ha : a.val.val.val ∈ U := by rw [eq];exact Submodule.subset_span (Set.mem_range_self a)
  exact ⟨⟨_,ha⟩,rfl⟩

theorem finite_ker (X : imageSpace (action x)) :
    X ∈ ker (finiteRows x) ↔ ∀ Y ∈ imageSpace (action x), trace ℂ V (X.val * Y) = 0 := by
  constructor
  · intro h
    let R := (trace ℂ V).comp (mulLeft ℂ X.val)
    have le : imageSpace (action x) ≤ ker R := by
      rw [← bounded x]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact congrFun (mem_ker.mp h) ⟨a,ha⟩
    exact fun _ hy => le hy
  intro h
  apply mem_ker.mpr
  funext a
  exact h _ (by rw [← bounded x];exact Submodule.subset_span ⟨a.val,a.property,rfl⟩)

theorem bounded_test :
    Detects (action x) ↔ ∀ X ∈ stage x (finrank ℂ (Module.End ℂ V)),
      (∀ y ∈ short x, trace ℂ V (X * y.val.val) = 0) → X = 0 := by
  rw [bounded x]
  constructor
  · intro h X hx e
    have a := (finite_ker x ⟨X,hx⟩).mp (mem_ker.mpr (funext fun y => e y.val y.property))
    exact (h X hx).mp (fun g => a _ (imagePoint _ g).property)
  intro h X hx
  constructor
  · intro e
    let f := (trace ℂ V).comp (mulLeft ℂ X)
    have le : imageSpace (action x) ≤ ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact e g
    exact h X hx (fun y hy => le (by rw [← bounded x];exact Submodule.subset_span ⟨y,hy,rfl⟩))
  rintro rfl _
  simp

theorem bounded_rank :
    Detects (action x) ↔
    finrank ℂ (stage x (finrank ℂ (Module.End ℂ V))) ≤
      finrank ℂ (Submodule.span ℂ (Set.range (finiteGram x))) := by
  rw [bounded_test,bounded x,← gram_range]
  have e := finrank_range_add_finrank_ker (finiteRows x)
  constructor
  · intro h
    have hz : ker (finiteRows x) = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      change y = 0
      exact Subtype.ext (h _ y.property fun a ha => congrFun (mem_ker.mp hy) ⟨a,ha⟩)
    rw [hz,finrank_bot,add_zero] at e
    exact e.ge
  intro le X hx h
  have hz : ker (finiteRows x) = ⊥ := Submodule.finrank_eq_zero.mp (by
    have hl := e.le.trans le
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (hl.trans (Nat.le_refl _))))
  have hu : (⟨X,hx⟩ : imageSpace (action x)) ∈ ker (finiteRows x) :=
    mem_ker.mpr (funext fun a => h a.val a.property)
  rw [hz] at hu
  exact congrArg Subtype.val (show (⟨X,hx⟩ : imageSpace (action x)) = 0 from hu)
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} (x : Fin n → G)

theorem same_kernel (j : Fin n) (hj : x j = 1) : ker (rows x) = ker (finiteRows x) := by
  ext X
  rw [finite_ker]
  constructor
  · intro h
    let f := (trace ℂ V).comp (mulLeft ℂ X.val)
    have le : imageSpace (action x) ≤ ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g,hg⟩,rfl⟩
      obtain ⟨v,e⟩ := leg_surj x j hj g⁻¹ ((hull x).inv_mem hg)
      have eq : (⟨LegExpr.read x v,leg_mem x v⟩ : hull x)⁻¹ = ⟨g,hg⟩ :=
        Subtype.ext (by simp [e])
      rw [← eq]
      exact congrFun (mem_ker.mp h) v
    exact fun _ hy => le hy
  intro h
  apply mem_ker.mpr
  funext v
  exact h _ (imagePoint (action x) (⟨_,leg_mem x v⟩ : hull x)⁻¹).property

def shortRank := finrank ℂ (Submodule.span ℂ (Set.range (finiteGram x)))

theorem rank_eq (j : Fin n) (hj : x j = 1) : shortRank x = traceRank x := by
  have h := finrank_range_add_finrank_ker (rows x)
  rw [same_kernel x j hj] at h
  unfold shortRank traceRank
  rw [← gram_range,← rows_range x j hj]
  exact Nat.add_right_cancel ((finrank_range_add_finrank_ker (finiteRows x)).trans h.symm)

theorem semi_detect : SemiTuple x ↔ Detects (action x) := by
  constructor
  · intro h
    exact Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection _ _ _ h
  intro h
  exact Conjectures.GeneralizedRamanujan.TraceImpliesSemisimple _ _ (action x)
    (fun X hx => (h X hx).mp)

theorem finite_test :
    SemiTuple x ↔ finrank ℂ (stage x (finrank ℂ (Module.End ℂ V))) ≤ shortRank x :=
  (semi_detect x).trans (bounded_rank x)

theorem rank_constant {y : Fin n → G} (j : Fin n) (hx : x j = 1) (hy : y j = 1)
    (e : ∀ f : invariantTuples G J n, f.val y = f.val x) :
    shortRank y = shortRank x := by
  rw [rank_eq x j hx,rank_eq y j hy,traceRank,traceRank,gram_eq x e]

theorem short_le : shortRank x ≤ spanRank x := by
  unfold shortRank spanRank
  rw [← gram_range]
  exact LinearMap.finrank_range_le _
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

def Weak (X : ℕ → Module.End ℂ V) (a : Module.End ℂ V) : Prop :=
  ∀ l : Module.Dual ℂ (Module.End ℂ V), Tendsto (fun i => l (X i)) atTop (𝓝 (l a))

variable {X Y : ℕ → Module.End ℂ V} {a b : Module.End ℂ V}

theorem Weak.ext (h : Weak X a) (k : Weak X b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,tendsto_nhds_unique (h l) (k l),sub_self]

theorem Weak.const (a : Module.End ℂ V) : Weak (fun _ => a) a :=
  fun _ => tendsto_const_nhds

theorem Weak.add (h : Weak X a) (k : Weak Y b) : Weak (fun i => X i + Y i) (a+b) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem Weak.smul (h : Weak X a) (c : ℂ) : Weak (fun i => c • X i) (c • a) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact tendsto_const_nhds.mul (h l)

variable [Module.Finite ℂ V]

theorem Weak.mul (h : Weak X a) (k : Weak Y b) : Weak (fun i => X i * Y i) (a*b) := by
  intro l
  let e := Module.finBasis ℂ (Module.End ℂ V)
  have split (u v : Module.End ℂ V) :
      l (u * v) = ∑ j, e.coord j u * (l.comp (mulLeft ℂ (e j))) v := by
    conv_lhs => arg -1;lhs;rw [← e.sum_repr u]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,comp_apply,mulLeft_apply]
    rfl
  simp_rw [split]
  exact tendsto_finsetSum _ (fun j _ => (h (e.coord j)).mul (k _))

omit [Module.Finite ℂ V] in
theorem polynomial_limit {m : ℕ} (p : TuplePolynomial (Module.End ℂ V) m)
    {u : ℕ → Fin m → (Module.End ℂ V)ˣ} {v : Fin m → (Module.End ℂ V)ˣ}
    (h : ∀ j, Weak (fun i => (u i j).val) (v j).val)
    (k : ∀ j, Weak (fun i => ((u i j)⁻¹).val) ((v j)⁻¹).val) :
    Tendsto (fun i => tupleEval p (u i)) atTop (𝓝 (tupleEval p v)) := by
  let z (w : Fin m → (Module.End ℂ V)ˣ) (d : Fin m × Bool × Module.Dual ℂ (Module.End ℂ V)) :=
    d.2.2 (if d.2.1 then (w d.1).val else ((w d.1)⁻¹).val)
  have hz : Tendsto (fun i => z (u i)) atTop (𝓝 (z v)) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨j,c,l⟩
    cases c
    · exact k j l
    exact h j l
  exact ((MvPolynomial.continuous_eval p).tendsto _).comp hz
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

def conj (g : G) (X : Module.End ℂ V) := g.val.val * X * (g.val⁻¹).val

theorem conj_mul (g : G) (X Y : Module.End ℂ V) :
    conj g (X * Y) = conj g X * conj g Y := by
  simp only [conj,mul_assoc]
  rw [← mul_assoc (g.val⁻¹).val,Units.inv_mul,one_mul]

variable (x : Fin n → G) (u : ℕ → G) [Module.Finite ℂ V]

theorem limit_space (h : ∀ j, ∃ Y, Weak (fun i => conj (u i) (x j).val.val) Y)
    (X : Module.End ℂ V) (hx : X ∈ imageSpace (action x)) :
    ∃ Y, Weak (fun i => conj (u i) X) Y := by
  have ball_lim (k : ℕ) (g : G) (hg : g ∈ ball x k) :
      ∃ Y, Weak (fun i => conj (u i) g.val.val) Y := by
    induction k generalizing g with
    | zero =>
      obtain rfl := (show g = 1 from hg)
      refine ⟨1,?_⟩
      simpa [conj] using (Weak.const (1 : Module.End ℂ V))
    | succ k ih =>
      rcases hg with m|⟨a,⟨j,rfl⟩,b,hb,rfl⟩
      · exact ih g m
      obtain ⟨Y,hY⟩ := h j
      obtain ⟨Z,hZ⟩ := ih b hb
      refine ⟨Y * Z,?_⟩
      simp only [Subgroup.coe_mul,Units.val_mul,conj_mul]
      exact hY.mul hZ
  rw [← bounded x] at hx
  induction hx using Submodule.span_induction with
  | mem _ e => obtain ⟨g,hg,rfl⟩ := e;exact ball_lim _ g hg
  | zero => exact ⟨0,by simpa [conj] using (Weak.const (0 : Module.End ℂ V))⟩
  | add a b _ _ ha hb =>
    obtain ⟨Y,hY⟩ := ha
    obtain ⟨Z,hZ⟩ := hb
    exact ⟨Y + Z,by simpa only [conj,mul_add,add_mul] using hY.add hZ⟩
  | smul c _ _ ha =>
    obtain ⟨Y,hY⟩ := ha
    exact ⟨c • Y,by simpa only [conj,mul_smul_comm,smul_mul_assoc] using hY.smul c⟩

theorem linear_limit (h : ∀ j, ∃ Y, Weak (fun i => conj (u i) (x j).val.val) Y) :
    ∃ L : imageSpace (action x) →ₗ[ℂ] Module.End ℂ V,
      ∀ X, Weak (fun i => conj (u i) X.val) (L X) := by
  choose f hf using fun X : imageSpace (action x) => limit_space x u h X.val X.property
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf⟩
  · intro a b
    apply (hf _).ext
    simpa only [Submodule.coe_add,conj,mul_add,add_mul] using (hf a).add (hf b)
  intro c a
  change f (c • a) = c • f a
  apply (hf _).ext
  simpa only [Submodule.coe_smul_of_tower,conj,mul_smul_comm,smul_mul_assoc] using (hf a).smul c
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

variable (x : Fin n → G) (u : ℕ → G)
  (L : imageSpace (action x) →ₗ[ℂ] Module.End ℂ V)
  (hL : ∀ X, Weak (fun i => conj (u i) X.val) (L X))

def valLim (g : hull x) := L (imagePoint (action x) g)
def moved (g : hull x) (i : ℕ) := u i * g.val * (u i)⁻¹

include hL in
theorem weak_val (g : hull x) :
    Weak (fun i => (moved x u g i).val.val) (valLim x L g) := hL _

include hL in
theorem lim_one : valLim x L 1 = 1 := by
  have e := weak_val x u L hL 1
  simp only [moved,Subgroup.coe_one,mul_one,mul_inv_cancel] at e
  exact e.ext (Weak.const _)

variable [Module.Finite ℂ V]
include hL in
theorem lim_mul (g k : hull x) : valLim x L (g*k) = valLim x L g * valLim x L k := by
  apply (weak_val x u L hL _).ext
  have e (i : ℕ) : moved x u (g*k) i = moved x u g i * moved x u k i := by
    simp only [moved,Subgroup.coe_mul];group
  simp_rw [e]
  exact (weak_val x u L hL g).mul (weak_val x u L hL k)

include hL in
theorem lift_limit (hG : UnitClosed G) :
    ∃ φ : hull x →* G, ∀ g, (φ g).val.val = valLim x L g := by
  let y : hull x → (Module.End ℂ V)ˣ := fun g =>
    ⟨valLim x L g,valLim x L g⁻¹,
      by rw [← lim_mul x u L hL,mul_inv_cancel,lim_one x u L hL],
      by rw [← lim_mul x u L hL,inv_mul_cancel,lim_one x u L hL]⟩
  have mem (g : hull x) : y g ∈ G := by
    apply hG
    intro q hq
    have inv (i : ℕ) : (moved x u g i).val⁻¹ = (moved x u g⁻¹ i).val := by
      simp [moved,mul_assoc]
    have e := polynomial_limit q (u := fun i _ => (moved x u g i).val)
      (v := fun _ => y g) (fun _ => weak_val x u L hL g)
      (fun _ => by simp_rw [inv];exact weak_val x u L hL g⁻¹)
    simp_rw [fun i => hq _ (moved x u g i).property] at e
    exact tendsto_nhds_unique e tendsto_const_nhds
  refine ⟨⟨⟨fun g => ⟨y g,mem g⟩,Subtype.ext (Units.ext (lim_one x u L hL))⟩,
    fun g k => Subtype.ext (Units.ext (lim_mul x u L hL g k))⟩,fun g => rfl⟩
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

variable (x : Fin n → G) (u : ℕ → G)
  (L : imageSpace (action x) →ₗ[ℂ] Module.End ℂ V)
  (hL : ∀ X, Weak (fun i => conj (u i) X.val) (L X))
  (φ : hull x →* G) (hφ : ∀ g, (φ g).val.val = valLim x L g)

def gens (j : Fin n) : hull x := ⟨x j,Subgroup.subset_closure (Set.mem_range_self j)⟩

include hφ in
theorem span_image : imageSpace (action (φ ∘ gens x)) ≤ range L := by
  have le : hull (φ ∘ gens x) ≤ φ.range := by
    unfold hull
    rw [Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact ⟨gens x j,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨a,rfl⟩ := le hg
  exact ⟨imagePoint (action x) a,(hφ a).symm⟩

include hL hφ in
theorem limit_tests (hu : ∀ i, (u i).val ∈ J) (f : invariantTuples G J n) :
    f.val (φ ∘ gens x) = f.val x := by
  obtain ⟨p,hp⟩ := f.property.1
  have le := polynomial_limit p (u := fun i j => (moved x u (gens x j) i).val)
    (v := fun j => (φ (gens x j)).val)
    (fun j => by rw [hφ];exact weak_val x u L hL _)
    (fun j => by
      have e (g : hull x) (i : ℕ) : (moved x u g i).val⁻¹ = (moved x u g⁻¹ i).val := by
        simp [moved,mul_assoc]
      simp_rw [e,← Subgroup.coe_inv,← map_inv,hφ]
      exact weak_val x u L hL _)
  have e (i : ℕ) : tupleEval p (fun j => (moved x u (gens x j) i).val) = f.val x :=
    (congrFun hp _).trans (f.property.2 (u i) (u i)⁻¹ (hu i) (J.inv_mem (hu i)) x)
  simp_rw [e] at le
  exact (congrFun hp _).symm.trans (tendsto_nhds_unique le tendsto_const_nhds)
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

variable [Module.Finite ℂ V]

def Contracts (J : Subgroup (Module.End ℂ V)ˣ) (x : Fin n → G) : Prop :=
  ∃ u : ℕ → G, (∀ i, (u i).val ∈ J) ∧
    (∀ j, ∃ Y, Weak (fun i => conj (u i) (x j).val.val) Y) ∧
    ∃ X ∈ stage x (finrank ℂ (Module.End ℂ V)), X ≠ 0 ∧ Weak (fun i => conj (u i) X) 0

theorem rank_loss {W U : Type} [AddCommGroup W] [AddCommGroup U]
    [Module ℂ W] [Module ℂ U] [Module.Finite ℂ W]
    (L : W →ₗ[ℂ] U) (X : W) (hne : X ≠ 0) (hk : L X = 0) :
    finrank ℂ (range L) < finrank ℂ W := by
  have pos : 0 < finrank ℂ (ker L) := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨⟨X,mem_ker.mpr hk⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) (finrank_range_add_finrank_ker L)

theorem drop_span (hG : UnitClosed G) (x : Fin n → G) (j : Fin n) (hj : x j = 1)
    (hc : Contracts J x) :
    ∃ y : Fin n → G, y j = 1 ∧ spanRank y < spanRank x ∧
      ∀ f : invariantTuples G J n, f.val y = f.val x := by
  obtain ⟨u,hu,h,X,hX,hne,hzero⟩ := hc
  rw [bounded x] at hX
  obtain ⟨L,hL⟩ := linear_limit x u h
  obtain ⟨φ,hφ⟩ := lift_limit x u L hL hG
  have lt := rank_loss L ⟨X,hX⟩ (fun e => hne (congrArg Subtype.val e)) ((hL ⟨X,hX⟩).ext hzero)
  refine ⟨φ ∘ gens x,?_,lt_of_le_of_lt (Submodule.finrank_mono (span_image x L φ hφ)) lt,
    limit_tests x u L hL φ hφ hu⟩
  rw [Function.comp_apply,show gens x j = 1 from Subtype.ext hj,map_one]

def ContractLaw (G J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ m (x : Fin m → G) (j : Fin m), x j = 1 → shortRank x < spanRank x → Contracts J x

theorem reduce (hG : UnitClosed G) (hc : ContractLaw G J) : ReduceTuples G J := by
  intro m
  have aux (r : ℕ) (x : Fin m → G) (j : Fin m) (hj : x j = 1) (hr : spanRank x ≤ r) :
      ∃ y : Fin m → G, y j = 1 ∧ SemiTuple y ∧
        ∀ f : invariantTuples G J m, f.val y = f.val x := by
    induction r using Nat.strong_induction_on generalizing x with
    | ind r ih =>
      by_cases h : shortRank x < spanRank x
      · obtain ⟨y,hy,hl,he⟩ := drop_span hG x j hj (hc _ x j hj h)
        obtain ⟨z,hz,hs,e⟩ := ih (spanRank y) (lt_of_lt_of_le hl hr) y hy le_rfl
        exact ⟨z,hz,hs,fun f => (e f).trans (he f)⟩
      exact ⟨x,hj,(finite_test x).mpr (by rw [bounded x]; exact le_of_not_gt h),fun _ => rfl⟩
  exact fun x j hj => aux _ x j hj le_rfl
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

structure Grading (g : G) (d : ℕ) where
  p : Fin d → Module.End ℂ V
  c : Fin d → ℂ
  sum : ∑ i, p i = 1
  nz : ∀ i, c i ≠ 0
  left : ∀ i, g.val.val * p i = c i • p i
  right : ∀ i, p i * g.val.val = c i • p i
  down : ∀ i j, j < i → ‖c i / c j‖ < 1

namespace Grading
variable {g : G} {d : ℕ} (D : Grading g d)
def block (X : Module.End ℂ V) (i j : Fin d) := D.p i * X * D.p j

def triangular (X : Module.End ℂ V) : Prop := ∀ i j, i < j → D.block X i j = 0

theorem expand (X : Module.End ℂ V) : ∑ i, ∑ j, D.block X i j = X := by
  simp only [block,← Finset.mul_sum,D.sum,mul_one,← Finset.sum_mul,one_mul]

theorem scale (X : Module.End ℂ V) (i j : Fin d) :
    conj g (D.block X i j) = (D.c i / D.c j) • D.block X i j := by
  have a : g.val.val * D.block X i j = D.c i • D.block X i j := by
    rw [block,← mul_assoc,← mul_assoc,D.left,smul_mul_assoc,smul_mul_assoc]
  have b : D.block X i j * g.val.val = D.c j • D.block X i j := by
    rw [block,mul_assoc,D.right,mul_smul_comm]
  apply g.val.isUnit.mul_left_inj.mp
  rw [conj,mul_assoc,Units.inv_mul,mul_one,a,smul_mul_assoc,b,smul_smul,div_mul_cancel₀ _ (D.nz j)]

theorem power (X : Module.End ℂ V) (i j : Fin d) (m : ℕ) :
    conj (g ^ m) (D.block X i j) = (D.c i / D.c j)^m • D.block X i j := by
  induction m with
  | zero => simp [conj]
  | succ m ih =>
    have e (u v : G) (Y : Module.End ℂ V) : conj (u*v) Y = conj u (conj v Y) := by
      simp [conj,mul_assoc]
    rw [pow_succ',e,ih,show ∀ (a : ℂ) Y, conj g (a • Y) = a • conj g Y from
      fun _ _ => by simp [conj],D.scale,smul_smul,pow_succ]
end Grading
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

namespace Grading
variable {g : G} {d : ℕ} (D : Grading g d)

def diagonal (X : Module.End ℂ V) := ∑ i, ∑ j, if i = j then D.block X i j else 0

theorem decay (X : Module.End ℂ V) (h : D.triangular X) (i j : Fin d) :
    Weak (fun m : ℕ => conj (g ^ m) (D.block X i j)) (if i = j then D.block X i j else 0) := by
  simp_rw [D.power]
  rcases lt_trichotomy i j with e|e|e
  · simp only [h i j e,smul_zero,ite_self]
    exact Weak.const _
  · subst j
    simp only [div_self (D.nz i),one_pow,one_smul,ite_true]
    exact Weak.const _
  rw [ite_eq_right e.ne']
  intro l
  simp only [map_smul,smul_eq_mul,map_zero]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (D.down i j e)).mul_const (l (D.block X i j))

theorem diagonal_limit (X : Module.End ℂ V) (h : D.triangular X) :
    Weak (fun m : ℕ => conj (g ^ m) X) (D.diagonal X) := by
  intro l
  have e (m : ℕ) : conj (g ^ m) X = ∑ i, ∑ j, conj (g ^ m) (D.block X i j) := by
    simp only [conj,← Finset.sum_mul,← Finset.mul_sum,D.expand]
  simp only [e,diagonal,map_sum]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => D.decay X h i j l))

theorem vanish (X : Module.End ℂ V) (h : ∀ i j, i ≤ j → D.block X i j = 0) :
    Weak (fun m : ℕ => conj (g ^ m) X) 0 := by
  have e := D.diagonal_limit X (fun i j hij => h i j hij.le)
  have hz : D.diagonal X = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · subst j;exact h i i le_rfl
    rfl
  rwa [hz] at e
end Grading
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

variable [Module.Finite ℂ V]

def FlagLaw (G J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ m (x : Fin m → G) (j : Fin m), x j = 1 → shortRank x < spanRank x →
  ∃ (g : G) (_ : g.val ∈ J) (d : ℕ) (D : Grading g d),
    (∀ k, D.triangular (x k).val.val) ∧
    ∃ X ∈ stage x (finrank ℂ (Module.End ℂ V)), X ≠ 0 ∧
      ∀ i j, i ≤ j → D.block X i j = 0

omit [Module.Finite ℂ V] in
theorem contract_flag (h : FlagLaw G J) : ContractLaw G J := by
  intro m x j hj hr
  obtain ⟨g,hg,d,D,ht,X,hX,hne,hz⟩ := h m x j hj hr
  refine ⟨fun i => g ^ i,fun i => ?_,fun k => ⟨_,D.diagonal_limit _ (ht k)⟩,
    X,hX,hne,D.vanish X hz⟩
  rw [Subgroup.coe_pow]
  exact J.pow_mem hg i

theorem reduce_flag (hG : UnitClosed G) (h : FlagLaw G J) : ReduceTuples G J :=
  reduce hG (contract_flag h)

theorem reduce_bound (hG : UnitClosed G) (h : FlagLaw G J)
    (x : Fin n → G) (j : Fin n) (hx : x j = 1) :
    ∃ y : Fin n → G, y j = 1 ∧ SemiTuple y ∧ spanRank y = shortRank x ∧
      ∀ f : invariantTuples G J n, f.val y = f.val x := by
  obtain ⟨y,hy,hs,e⟩ := reduce_flag hG h n x j hx
  have le := (finite_test y).mp hs
  rw [bounded y] at le
  exact ⟨y,hy,hs,(le.antisymm (short_le y)).trans (rank_constant x j hx hy e),e⟩
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

def unipotentPart (U : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ a ∈ U, IsNilpotent (a.val - 1)

def normalPart (U K : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  U ≤ K ∧ ∀ a ∈ K, ∀ b ∈ U, a * b * a⁻¹ ∈ U

def CompleteLaw (V : Type) [AddCommGroup V] [Module ℂ V] : Prop :=
  ∀ K : Subgroup (Module.End ℂ V)ˣ, UnitClosed K →
    (∀ U, normalPart U K → unipotentPart U → U = ⊥) →
    (linearRep (MonoidHom.id K)).IsSemisimpleRepresentation

def ParabolicLaw (G J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ U : Subgroup (Module.End ℂ V)ˣ, U ≤ G → U ≠ ⊥ → unipotentPart U →
  ∃ (g : G) (_ : g.val ∈ J) (d : ℕ) (D : Grading g d),
    (∀ a : G, (∀ b ∈ U, a.val * b * a.val⁻¹ ∈ U) →
      (∀ b ∈ U, a.val⁻¹ * b * a.val ∈ U) → D.triangular a.val.val) ∧
    (∀ b ∈ U, ∀ i j, i ≤ j → D.block (b.val - 1) i j = 0)

variable [Module.Finite ℂ V]

def envelope (x : Fin n → G) : Subgroup (Module.End ℂ V)ˣ :=
  { carrier := {a | a ∈ G ∧ a.val ∈ imageSpace (action x)}
    one_mem' := ⟨G.one_mem,by rw [← bounded x];exact stage_one _ _⟩
    mul_mem' := fun ha hb => ⟨G.mul_mem ha.1 hb.1,image_mul _ _ ha.2 _ hb.2⟩
    inv_mem' := by
      intro a ha
      refine ⟨G.inv_mem ha.1,?_⟩
      let S := imageSpace (action x)
      let f : S →ₗ[ℂ] S := (mulLeft ℂ a.val).restrict (image_mul _ _ ha.2)
      have hi : Function.Injective f := fun _ _ e =>
        Subtype.ext (a.isUnit.mul_right_inj.mp (congrArg Subtype.val e))
      obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi
        ⟨1,by unfold S;rw [← bounded x];exact stage_one _ _⟩
      have e : a.val * y.val = 1 := congrArg Subtype.val hy
      have eq := a.isUnit.mul_right_inj.mp (e.trans (Units.mul_inv a).symm)
      exact eq ▸ y.property }

theorem closed_envelope (hG : UnitClosed G) (x : Fin n → G) : UnitClosed (envelope x) := by
  intro a ha
  refine ⟨hG a (fun q h => ha q (fun y hy => h y hy.1)),?_⟩
  by_contra hn
  obtain ⟨l,hl,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let p : TuplePolynomial (Module.End ℂ V) 1 := MvPolynomial.X (0,true,l)
  have hc (u : (Module.End ℂ V)ˣ) : tupleEval p (fun _ => u) = l u.val :=
    MvPolynomial.eval_X _
  apply hl
  rw [← hc]
  exact ha p (by
    intro y hy
    rw [hc]
    have m : l y.val ∈ Submodule.map l (imageSpace (action x)) := ⟨_,hy.2,rfl⟩
    rw [e] at m
    exact m)

theorem envelope_span (x : Fin n → G) :
    imageSpace (linearRep (MonoidHom.id (envelope x))) = imageSpace (action x) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact g.property.2
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact Submodule.subset_span ⟨⟨g.val.val,g.val.property,(imagePoint (action x) g).property⟩,rfl⟩
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3 GRTrace Module LinearMap Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ}
  {n : ℕ}

variable [Module.Finite ℂ V]

theorem radical_witness (hG : UnitClosed G) (h : CompleteLaw V)
    (x : Fin n → G) (hr : shortRank x < spanRank x) :
    ∃ U, normalPart U (envelope x) ∧ unipotentPart U ∧ U ≠ ⊥ := by
  by_contra! hn
  have hs := semisimple_of_span (envelope_span x) (h _ (closed_envelope hG x) hn)
  have le := (finite_test x).mp hs
  rw [bounded x] at le
  exact hr.not_ge le

theorem flag_of_parabolic (hG : UnitClosed G) (h : CompleteLaw V)
    (hp : ParabolicLaw G J) : FlagLaw G J := by
  intro m x _ _ hr
  obtain ⟨U,hn,hu,ht⟩ := radical_witness hG h x hr
  obtain ⟨g,hg,d,D,ha,hb⟩ := hp U (fun _ hx => (hn.1 hx).1) ht hu
  refine ⟨g,hg,d,D,?_,?_⟩
  · intro k
    have he : (x k).val ∈ envelope x := ⟨(x k).property,(imagePoint (action x) (gens x k)).property⟩
    apply ha _ (hn.2 _ he)
    simpa only [inv_inv] using hn.2 _ ((envelope x).inv_mem he)
  obtain ⟨⟨b,hbU⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ht
  refine ⟨b.val - 1,?_,sub_ne_zero.mpr (fun e => hne (Subtype.ext (Units.ext e))),hb b hbU⟩
  rw [bounded x]
  exact (imageSpace (action x)).sub_mem (hn.1 hbU).2 (show (1 : (Module.End ℂ V)ˣ) ∈
    envelope x from (envelope x).one_mem).2

theorem reduce_groups (hG : UnitClosed G) (h : CompleteLaw V)
    (hp : ParabolicLaw G J) : ReduceTuples G J :=
  reduce_flag hG (flag_of_parabolic hG h hp)
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3 Field
open ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {F V U : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (B : DualFrame (absoluteGaloisGroup F) V)
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)

def traceCoefficient : Coefficient B.G B.J 2 :=
  canonical (wordOfTest B.sub (pairTrace B.G B.J) (pairLegs (1 : absoluteGaloisGroup F)))

def TraceLegUnramified : Prop :=
  ∃ S : Set (Place F), S.Finite ∧ ∀ v ∉ S, ∀ A : ValuationSubring (AlgebraicClosure F),
    Above v A → ∀ g : A.inertiaSubgroup F,
      (L 2).act (traceCoefficient B) (pairLegs (show absoluteGaloisGroup F from g.val.val)) = 1

theorem inertia_leg (h : TraceLegUnramified B L) : InertiaLaw B (wordOperator L) := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  intro v hv A hA g a
  let b : absoluteGaloisGroup F := g.val.val
  have hb : (L 2).act (traceCoefficient B) (pairLegs b) = 1 := he v hv A hA g
  refine ⟨1,?_⟩
  rw [pow_one]
  apply sub_eq_zero.mpr
  apply Subtype.ext
  change threeSteps (L 2) (pairLegs (b*a)) (traceCoefficient B) =
    threeSteps (L 2) (pairLegs a) (traceCoefficient B)
  have e : pairLegs (b*a) = pairLegs b * pairLegs a := by
    funext i
    by_cases hi : i = 0 <;> simp [pairLegs,hi]
  rw [e,threeSteps,threeSteps,map_mul,hb,one_mul]

def SectorSupport : Prop :=
  ∀ (g : absoluteGaloisGroup F) (f : invariantTuples B.G B.J 1),
    (∀ x : Fin 1 → B.G, B.proj (x 0) = B.action g → f.val x = 0) →
    threeSteps (L 1) (fun _ => g) (canonical (wordOfTest B.sub f (fun _ => g))) = 0

theorem component_leg (r : OperatorRelations (wordOperator L) B.sub ι)
    (h : SectorSupport B L) : ComponentLaw B (wordOperator L) := by
  intro g
  obtain ⟨f,hf⟩ := component_test B (B.action g)
  refine ⟨f,hf,?_⟩
  have e : r.evaluate (fun _ : Fin 1 => g) (f - 1) = 0 := by
    apply Subtype.ext
    apply h g (f - 1)
    intro x hx
    change f.val x - 1 = 0
    exact sub_eq_zero.mpr ((hf x).mpr hx)
  rw [map_sub,map_one] at e
  exact ⟨1,(pow_one _).trans e⟩
end
end GRPoint

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (D : ∀ t, SplitFiniteTranslations B.G B.J t)
    (hR : CompleteLaw (Fin m → ℂ)) (hP : ParabolicLaw B.G B.J)
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include D hR hP hf r ha hi hπ hne hℓ in
theorem leg_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ D (reduce_groups (frame_closed B) hR hP) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include D hR hP hf r ha hi hπ hne hℓ in
theorem leg_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L D hR hP hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
