import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage01
import Mathlib.Tactic.Tauto
import Mathlib.Data.Int.Interval

section ArchiveRootEstimate
section PartCluster

noncomputable section
open Finset
namespace PeresOne.Edges
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  (G : Edges E V)

def inside (C : Finset V) : Option V → Prop
  | none => True
  | some j => j ∈ C

instance (C : Finset V) (z : Option V) : Decidable (inside C z) := by
  cases z <;> unfold inside <;> infer_instance

def inner (C : Finset V) :=
  univ.filter (fun i => inside C (G.left i) ∧ inside C (G.right i))

def outer (C : Finset V) :=
  univ.filter (fun i => ¬inside C (G.left i) ∧ ¬inside C (G.right i))

def cut (C : Finset V) := univ \ (G.inner C ∪ G.outer C)

omit [DecidableEq E] [Fintype V] in
theorem inner_outer (C : Finset V) : Disjoint (G.inner C) (G.outer C) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  exact (mem_filter.mp hj).2.1 (mem_filter.mp hi).2.1

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem inside_iff (S : Finset E) (a : Option V) :
    inside (G.root S) a ↔ ∀ R : Option V → Prop, R none →
      (∀ i ∈ S, R (G.left i) ↔ R (G.right i)) → R a := by
  cases a with
  | none => exact ⟨fun _ _ h _ => h, fun _ => trivial⟩
  | some j => exact G.mem_root S j

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem closed_root (S : Finset E) (i : E) (hi : i ∈ S) :
    inside (G.root S) (G.left i) ↔ inside (G.root S) (G.right i) := by
  rw [G.inside_iff,G.inside_iff]
  exact ⟨fun hh R h hr => (hr i hi).mp (hh R h hr),
         fun hh R h hr => (hr i hi).mpr (hh R h hr)⟩

theorem keep_inner {C : Finset V} {S : Finset E} (h : G.root S = C) :
    G.root (S ∩ G.inner C) = C ∧ S ⊆ G.inner C ∪ G.outer C := by
  have hc : ∀ i ∈ S, inside C (G.left i) ↔ inside C (G.right i) :=
    fun i hi => h ▸ G.closed_root S i hi
  constructor
  · apply le_antisymm
    · exact (G.root_mono inter_subset_left).trans h.le
    intro j hj
    rw [G.mem_root]
    intro R h0 he
    have hj' : G.reaches S j := (G.mem_root S j).mp (by rwa [h])
    refine (hj' (fun a => inside C a ∧ R a) ⟨trivial,h0⟩ ?_).2
    intro i hi
    by_cases ha : inside C (G.left i)
    · have hi' : i ∈ S ∩ G.inner C := mem_inter.mpr
        ⟨hi,mem_filter.mpr ⟨mem_univ _,ha,(hc i hi).mp ha⟩⟩
      exact and_congr (hc i hi) (he i hi')
    · simp [ha, (hc i hi).not.mp ha]
  · intro i hi
    simp only [mem_union,inner,outer,mem_filter,mem_univ,true_and]
    by_cases ha : inside C (G.left i)
    · exact Or.inl ⟨ha,(hc i hi).mp ha⟩
    · exact Or.inr ⟨ha,(hc i hi).not.mp ha⟩

theorem add_outer {C : Finset V} {S T : Finset E} (h : G.root S = C)
    (ht : T ⊆ G.outer C) : G.root (S ∪ T) = C := by
  apply le_antisymm
  · intro j hj
    apply (G.mem_root (S ∪ T) j).mp hj (inside C) trivial
    intro i hi
    rcases mem_union.mp hi with hs|ht'
    · rw [← h]
      exact G.closed_root S i hs
    · obtain ⟨hl,hr⟩ := (mem_filter.mp (ht ht')).2
      simp [hl,hr]
  · exact h.ge.trans (G.root_mono subset_union_left)

def pieces (C : Finset V) : Finset (Finset E) :=
  (G.inner C).powerset.filter (fun S => G.root S = C)

theorem component_sum (C : Finset V) (f : Finset E → ℝ) :
    (∑ S, if G.root S = C then f S else 0) =
      ∑ S ∈ G.pieces C, ∑ T ∈ (G.outer C).powerset, f (S ∪ T) := by
  rw [← sum_filter,← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2)
    (fun U _ => (U ∩ G.inner C,U ∩ G.outer C)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S,T⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,G.add_outer (mem_filter.mp hs).2 (mem_powerset.mp ht)⟩
  · intro U hu
    obtain ⟨hs,_⟩ := G.keep_inner (mem_filter.mp hu).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hs⟩,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨S,T⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have ha : S ⊆ G.inner C := mem_powerset.mp (mem_filter.mp hs).1
    have hb : T ⊆ G.outer C := mem_powerset.mp ht
    have hd := disjoint_left.mp (G.inner_outer C)
    apply Prod.ext <;> dsimp
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,g⟩ => h.elim id (fun k => (hd g (hb k)).elim),
        fun h => ⟨Or.inl h,ha h⟩⟩
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,g⟩ => h.elim (fun k => (hd (ha k) g).elim) id,
        fun h => ⟨Or.inr h,hb h⟩⟩
  · intro U hu
    have hh := (G.keep_inner (mem_filter.mp hu).2).2
    exact by dsimp; rw [←inter_union_distrib_left,inter_eq_left.mpr hh]

def core (C : Finset V) (a b : E → ℝ) :=
  ∑ S ∈ G.pieces C, (∏ i ∈ S, a i) * ∏ i ∈ G.inner C \ S, b i

theorem component_split (C : Finset V) (a b : E → ℝ) :
    roots G (chooseMass a b) C =
      G.core C a b * (∏ i ∈ G.outer C, (a i + b i)) * ∏ i ∈ G.cut C, b i := by
  unfold roots core
  rw [G.component_sum,Finset.prod_add, sum_mul, sum_mul]
  refine sum_congr rfl fun S hs => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun T ht => ?_
  have ha : S ⊆ G.inner C := mem_powerset.mp (mem_filter.mp hs).1
  have hb : T ⊆ G.outer C := mem_powerset.mp ht
  have hd := G.inner_outer C
  have hd' : Disjoint (G.inner C \ S) (G.outer C \ T) :=
    hd.mono sdiff_subset sdiff_subset
  have hu : Disjoint ((G.inner C \ S) ∪ (G.outer C \ T)) (G.cut C) := by
    refine disjoint_left.mpr ?_
    intro i hi hic
    apply (mem_sdiff.mp hic).2
    exact mem_union.mpr ((mem_union.mp hi).imp (fun k => (mem_sdiff.mp k).1)
      (fun k => (mem_sdiff.mp k).1))
  have he : univ \ (S ∪ T) = ((G.inner C \ S) ∪ (G.outer C \ T)) ∪ G.cut C := by
    ext i
    have ha' : i ∈ S → i ∈ G.inner C := fun h => ha h
    have hb' : i ∈ T → i ∈ G.outer C := fun h => hb h
    have hh : i ∈ G.inner C → i ∉ G.outer C := fun h => disjoint_left.mp hd h
    simp only [mem_sdiff,mem_union,mem_univ,cut,true_and]
    tauto
  unfold chooseMass
  rw [prod_union (hd.mono ha hb),he,prod_union hu,prod_union hd']
  ring

end PeresOne.Edges
end
end PartCluster

section PartWeights

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

def coupling (x : V → ℝ) : Sum I V → ℝ
  | .inl i => G.c i * (x (G.u i) * x (G.v i))
  | .inr j => b j * x j

def off (x : V → ℝ) (e : Sum I V) := Real.exp (-(G.activity b x e))
def on (x : V → ℝ) (e : Sum I V) := Real.exp (G.coupling b x e) - G.off b x e

def bondDensity (S : Masks I V) (x : V → ℝ) :=
  weight x * chooseMass (G.on b x) (G.off b x) S

def rootDensity (C : Finset V) (x : V → ℝ) :=
  ∑ S, if G.graph.root S = C then G.bondDensity b S x else 0

def coreWeight (C : Finset V) (x : V → ℝ) :=
  G.graph.core C (G.on b x) (G.off b x)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem coupling_signed (x : V → ℝ) (σ : Signs V) (e : Sum I V) :
    G.coupling b (signed σ (magnitudes x)) e = G.activity b x e * character G.graph e σ := by
  cases e with
  | inl i => simp [coupling,activity,signed,magnitudes,character,graph]; ring
  | inr j => simp [coupling,activity,signed,magnitudes,character,graph,spin]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem off_signed (x : V → ℝ) (σ : Signs V) (e : Sum I V) :
    G.off b (signed σ (magnitudes x)) e = noEdge (G.activity b x) e := by
  have h (j : V) : |signed σ (magnitudes x) j| = |x j| := by
    rcases spin_pm σ (some j) with he|he <;> simp [signed,he,magnitudes]
  unfold off noEdge
  cases e <;> simp [activity,h]

omit [DecidableEq V] in
theorem weight_signed (x : V → ℝ) (σ : Signs V) :
    weight (signed σ (magnitudes x)) = weight x := by
  have he : pair (signed σ (magnitudes x)) (signed σ (magnitudes x)) = pair x x := by
    apply sum_congr rfl
    intro j _
    rcases spin_pm σ (some j) with h|h <;> simp [signed,h,magnitudes,←sq]
  rw [weight,he]; rfl

theorem bond_signed (S : Masks I V) (x : V → ℝ) (σ : Signs V) :
    G.bondDensity b S (signed σ (magnitudes x)) =
      weight x * openWeight G.graph (G.activity b x) σ S := by
  simp only [bondDensity,weight_signed,openWeight,chooseMass,on,off_signed,coupling_signed,boltz]

omit [Fintype V] [DecidableEq V] in
theorem signed_self (x : V → ℝ) : signed (signOf x) (magnitudes x) = x := by
  funext j
  by_cases h : x j < 0
  · simp [signed,magnitudes,spin,signOf,h,abs_of_neg h]
  · simp [signed,magnitudes,spin,signOf,h,abs_of_nonneg (not_lt.mp h)]

theorem bond_nonneg (hb : ∀ j, 0 ≤ b j) (S : Masks I V) (x : V → ℝ) :
    0 ≤ G.bondDensity b S x := by
  have he := G.bond_signed b S x (signOf x)
  rw [signed_self] at he
  rw [he]
  exact mul_nonneg (Real.exp_pos _).le (openWeight_nonneg _ (G.activity_nonneg b hb x) _ _)

theorem sum_bonds (x : V → ℝ) : ∑ S, G.bondDensity b S x = G.density b univ x := by
  have he (S) := G.bond_signed b S x (signOf x)
  simp only [signed_self] at he
  have hm := G.density_point b univ x (signOf x)
  rw [signed_self] at hm
  simp_rw [he]
  rw [← mul_sum, sum_fixed_sign, hm]

theorem bond_continuous (S : Masks I V) : Continuous (G.bondDensity b S) := by
  have hh : ∀ e, Continuous fun x => G.coupling b x e := by
    intro e; cases e <;> unfold coupling <;> fun_prop
  have hw := G.activity_continuous b
  have hp := weight_continuous (V := V)
  unfold bondDensity chooseMass on off
  fun_prop

theorem bond_ok {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Masks I V) :
    Integrable (G.bondDensity b S) volume := by
  refine (G.density_integrable b h hb univ).mono' (G.bond_continuous b S).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (G.bond_nonneg b hb S x),← G.sum_bonds b x]
  exact single_le_sum (fun T _ => G.bond_nonneg b hb T x) (mem_univ S)

theorem root_ok {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (C : Finset V) :
    Integrable (G.rootDensity b C) volume := by
  refine integrable_finsetSum _ fun S _ => ?_
  by_cases he : G.graph.root S = C
  · simpa only [he,ite_true] using G.bond_ok b h hb S
  · simp [he]

theorem root_nonneg (hb : ∀ j, 0 ≤ b j) (C : Finset V) (x : V → ℝ) :
    0 ≤ G.rootDensity b C x :=
  sum_nonneg fun S _ => ite_nonneg (G.bond_nonneg b hb S x) le_rfl

theorem sum_roots (x : V → ℝ) : ∑ C, G.rootDensity b C x = G.density b univ x := by
  unfold rootDensity
  rw [sum_comm, ← G.sum_bonds]
  exact sum_congr rfl fun S _ => by simp

theorem on_root {C : Finset V} {x : V → ℝ} (h : G.rootDensity b C x ≠ 0) :
    C ⊆ positive x := by
  obtain ⟨S,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases he : G.graph.root S = C
  · rw [ite_eq_left he] at hs
    have ha := G.bond_signed b S x (signOf x)
    rw [signed_self] at ha
    rw [ha] at hs
    have hh := root_positive G.graph (G.activity b x) (signOf x) x S (right_ne_zero_of_mul hs)
    rw [he,signed_self] at hh
    exact hh
  · simp [he] at hs

theorem bond_integral {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Masks I V) :
    mix volume weight (fun x => opened G.graph (G.activity b x)) S =
      (Fintype.card (Signs V) : ℝ) * ∫ x, G.bondDensity b S x := by
  rw [← full_spin_integral (G.bondDensity b S) (G.bond_ok b h hb S)]
  simp only [mix,opened,bond_signed,mul_sum]

theorem bonds_eq {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Masks I V) :
    G.bonds b S = (∫ x, G.bondDensity b S x) / (∫ x, G.density b univ x) := by
  have hw : ∀ x : V → ℝ, 0 ≤ weight x := fun x => (Real.exp_pos _).le
  have hh := opened_ok hw
    (G.activity_nonneg b hb) weight_continuous (G.activity_continuous b)
    (G.part_integrable b h hb univ)
  unfold bonds normalized
  rw [opened_total hh,G.partition_density b h hb,G.bond_integral b h hb]
  exact mul_div_mul_left _ _ (by positivity)

theorem roots_eq {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (C : Finset V) :
    roots G.graph (G.bonds b) C =
      (∫ x, G.rootDensity b C x) / (∫ x, G.density b univ x) := by
  unfold roots rootDensity
  simp_rw [← sum_filter]
  rw [integral_finsetSum _ (fun S _ => G.bond_ok b h hb S),sum_div]
  exact sum_congr rfl fun S _ => G.bonds_eq b h hb S

theorem core_nonneg (hb : ∀ i, 0 ≤ b i) (C : Finset V) (x : V → ℝ) :
    0 ≤ G.coreWeight b C x := by
  refine sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun e _ => ?_)
    (prod_nonneg fun e _ => (Real.exp_pos _).le)
  have ho := G.off_signed b x (signOf x) e
  have hc := G.coupling_signed b x (signOf x) e
  rw [signed_self] at ho hc
  unfold on
  rw [ho,hc]
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  rcases character_pm G.graph e (signOf x) with h|h <;> rw [h] <;>
    linarith [G.activity_nonneg b hb x e]

theorem root_split (C : Finset V) (x : V → ℝ) :
    G.rootDensity b C x = weight x * (G.coreWeight b C x *
      Real.exp (∑ i ∈ G.graph.outer C, G.coupling b x i) *
      Real.exp (-(∑ i ∈ G.graph.cut C, G.activity b x i))) := by
  have he : G.rootDensity b C x = weight x *
       roots G.graph (chooseMass (G.on b x) (G.off b x)) C := by
    simp [rootDensity,bondDensity,roots,mul_sum,mul_ite]
  rw [he,G.graph.component_split,Real.exp_sum,← sum_neg_distrib,Real.exp_sum]
  simp only [coreWeight,on,sub_add_cancel,off]

end PeresOne.Network
end
end PartWeights

section PartExterior

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (G : Network I V) (b : V → ℝ) (C : Finset V)

def graft (y x : V → ℝ) (i : V) := if i ∈ C then y i else x i

def outside : Network I V where
  u := G.u
  v := G.v
  c i := if G.u i ∉ C ∧ G.v i ∉ C then G.c i else 0
  nonneg i := ite_nonneg (G.nonneg i) le_rfl

def price (y : V → ℝ) (j : V) :=
  if j ∈ C then 0 else b j + G.step univ (graft C (magnitudes y) 0) j

theorem safe_outside {θ : ℝ} (h : G.Safe θ) : (G.outside C).Safe θ := by
  refine ⟨h.1,fun x => le_trans ?_ (h.2 x)⟩
  unfold step
  refine sum_le_sum fun i _ => ?_
  simp only [link,mem_univ,ite_true,outside]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl))
  split
  · exact le_rfl
  · exact G.nonneg _

theorem price_nonneg (hb : ∀ j, 0 ≤ b j) (y : V → ℝ) (j : V) :
    0 ≤ G.price b C y j := by
  unfold price
  refine ite_nonneg le_rfl (add_nonneg (hb j) (sum_nonneg fun i _ => ?_))
  refine mul_nonneg (G.link_bounds _ i).1 ?_
  have hx (z : V) : 0 ≤ graft C (magnitudes y) 0 z :=
    ite_nonneg (abs_nonneg _) le_rfl
  exact add_nonneg (ite_nonneg (hx _) le_rfl) (ite_nonneg (hx _) le_rfl)

theorem price_pair (y x : V → ℝ) :
    penalty (G.price b C y) x =
      pair b (graft C 0 (magnitudes x)) +
      pair (graft C 0 (magnitudes x)) (G.step univ (graft C (magnitudes y) 0)) := by
  unfold penalty pair
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ C <;> simp [price,hj,graft]; ring

theorem cut_iff (e : Sum I V) : e ∈ G.graph.cut C ↔
    ¬ ((Edges.inside C (G.graph.left e) ∧ Edges.inside C (G.graph.right e)) ∨
       (¬Edges.inside C (G.graph.left e) ∧ ¬ Edges.inside C (G.graph.right e))) := by
  simp only [Edges.cut,mem_sdiff,mem_univ,true_and,mem_union,Edges.inner,Edges.outer,mem_filter]

theorem price_cut (y x : V → ℝ) :
    ∑ e ∈ G.graph.cut C, G.activity b (graft C y x) e = penalty (G.price b C y) x := by
  rw [G.price_pair, G.pair_step]
  rw [show G.graph.cut C = univ.filter (fun e => e ∈ G.graph.cut C) from by ext; simp]
  rw [sum_filter,Fintype.sum_sum_type,add_comm]
  simp only [G.cut_iff C]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ C <;>
      simp [graph,Edges.inside,hj,activity,graft,magnitudes]
  · apply sum_congr rfl
    intro i _
    by_cases hu : G.u i ∈ C <;> by_cases hv : G.v i ∈ C <;>
      simp [graph,Edges.inside,link,hu,hv,activity,graft,magnitudes,mul_comm]

theorem exterior_coupling (y x : V → ℝ) :
    ∑ e ∈ G.graph.outer C, G.coupling b (graft C y x) e =
    ∑ i, (G.outside C).link univ i * (x (G.u i) * x (G.v i)) := by
  rw [Edges.outer,sum_filter,Fintype.sum_sum_type]
  have h0 (j : V) : ¬(¬ Edges.inside C (G.graph.left (Sum.inr j)) ∧
        ¬ Edges.inside C (G.graph.right (Sum.inr j))) := by simp [graph,Edges.inside]
  simp only [h0, ite_false, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i _
  by_cases hu : G.u i ∈ C <;> by_cases hv : G.v i ∈ C <;>
    simp [graph,Edges.inside,link,hu,hv,coupling,graft,outside]

omit [DecidableEq I] in
theorem constant_inner {e : Sum I V} (he : e ∈ G.graph.inner C) (y x : V → ℝ) :
    G.on b (graft C y x) e = G.on b y e ∧ G.off b (graft C y x) e = G.off b y e := by
  cases e with
  | inl i =>
    have hh : G.u i ∈ C ∧ G.v i ∈ C := (mem_filter.mp he).2
    simp [on,off,coupling,activity,graft,hh.1,hh.2]
  | inr j =>
    have hh : j ∈ C := (mem_filter.mp he).2.1
    simp [on,off,coupling,activity,graft,hh]

theorem core_graft (y x : V → ℝ) :
    G.coreWeight b C (graft C y x) = G.coreWeight b C y := by
  unfold coreWeight Edges.core
  refine sum_congr rfl fun S hs => ?_
  have hS := mem_powerset.mp (mem_filter.mp hs).1
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => (G.constant_inner b C (hS hi) y x).1)
    (prod_congr rfl fun i hi => (G.constant_inner b C (mem_sdiff.mp hi).1 y x).2)

theorem pair_graft (y x : V → ℝ) :
    pair (graft C y x) (graft C y x) + pair (graft C x y) (graft C x y) =
      pair y y + pair x x := by
  unfold pair
  rw [←sum_add_distrib, ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ C <;> simp [graft,hj,add_comm]

theorem graft_factor (y x : V → ℝ) :
    G.rootDensity b C (graft C y x) * weight (graft C x y) =
      (G.coreWeight b C y * weight y) * (G.outside C).damp (G.price b C y) x := by
  rw [G.root_split,G.core_graft,G.exterior_coupling,G.price_cut]
  let A := G.coreWeight b C y
  let L := ∑ i, (G.outside C).link univ i * (x (G.u i) * x (G.v i))
  let B := penalty (G.price b C y) x
  have he : weight (graft C y x) * weight (graft C x y) = weight y * weight x := by
    unfold weight
    rw [←Real.exp_add, ←Real.exp_add]
    congr 1
    linarith only [pair_graft C y x]
  have hd : (G.outside C).damp (G.price b C y) x = weight x * Real.exp L * Real.exp (-B) := by
    rw [damp,weight,← Real.exp_add,← Real.exp_add]
    simp only [energy,sub_eq_add_neg]
    rfl
  rw [hd]
  change weight _ * (A * Real.exp L * Real.exp (-B)) * weight _ =
    (A * weight y) * (weight x * Real.exp L * Real.exp (-B))
  calc
    _ = (weight (graft C y x) * weight (graft C x y)) * (A * Real.exp L * Real.exp (-B)) := by ring
    _ = _ := by rw [he]; ring

end PeresOne.Network
end
end PartExterior

section PartShuffle

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)

def switchIndex : Sum V V → Sum V V
  | .inl i => if i ∈ C then .inl i else .inr i
  | .inr i => if i ∈ C then .inr i else .inl i

omit [Fintype V] in
theorem switch_inv : Function.Involutive (switchIndex C) := by
  rintro (i|i) <;> by_cases hi : i ∈ C <;> simp [switchIndex,hi]

def switchEquiv : Sum V V ≃ Sum V V := (switch_inv C).toPerm

abbrev splitCoord (V : Type*) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Sum V V => ℝ)

def coordMap :=
  ((splitCoord V).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Sum V V => ℝ) (switchEquiv C))).trans (splitCoord V)

theorem coord_preserving :
    MeasurePreserving (coordMap C) (volume.prod volume) (volume.prod volume) := by
  have he := measurePreserving_sumPiEquivProdPi (fun _ : Sum V V => (volume : Measure ℝ))
  have hp := measurePreserving_piCongrLeft (fun _ : Sum V V => (volume : Measure ℝ)) (switchEquiv C)
  exact ((MeasurePreserving.symm _ he).trans hp).trans he

omit [Fintype V] in
theorem coord_apply (y x : V → ℝ) :
    coordMap C (y,x) = (graft C y x, graft C x y) := by
  let w := (splitCoord V).symm (y,x)
  let z := MeasurableEquiv.piCongrLeft (fun _ : Sum V V => ℝ) (switchEquiv C) w
  have hl (i : V) : z (switchIndex C (Sum.inl i)) = y i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (switchEquiv C) w (Sum.inl i)
  have hr (i : V) : z (switchIndex C (Sum.inr i)) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (switchEquiv C) w (Sum.inr i)
  apply Prod.ext
  · funext i
    change z (Sum.inl i) = graft C y x i
    by_cases hi : i ∈ C
    · simpa only [switchIndex,hi,ite_true,graft] using hl i
    · simpa only [switchIndex,hi,ite_false,graft] using hr i
  · funext i
    change z (Sum.inr i) = graft C x y i
    by_cases hi : i ∈ C
    · simpa only [switchIndex,hi,ite_true,graft] using hr i
    · simpa only [switchIndex,hi,ite_false,graft] using hl i

omit [DecidableEq V] in
theorem weight_ok : Integrable (weight (V := V)) volume := by
  have he (x : V → ℝ) : weight x = ∏ i, Real.exp (-(1/2:ℝ) * x i ^ 2) := by
    rw [weight,←Real.exp_sum,←mul_sum]
    simp only [pair,sq]
    congr 1
    ring
  rw [show weight (V := V) = _ from funext he]
  exact Integrable.fintype_prod (μ := fun _ : V => (volume : Measure ℝ))
    (f := fun _ : V => fun x : ℝ => Real.exp (-(1/2:ℝ) * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq (by norm_num))

omit [DecidableEq V] in
theorem weight_positive : 0 < ∫ x : V → ℝ, weight x :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) weight_continuous weight_ok
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

def integrateOut (f : (V → ℝ) → ℝ) (y : V → ℝ) :=
  ∫ x, f (graft C y x) * weight (graft C x y)

theorem integrateOut_ok {f : (V → ℝ) → ℝ} (hf : Integrable f volume) :
    Integrable (integrateOut C f) volume ∧
    ∫ y, integrateOut C f y = (∫ x, f x) * ∫ y : V → ℝ, weight y := by
  let p := fun z : (V → ℝ) × (V → ℝ) => f z.1 * weight z.2
  have hp : Integrable p (volume.prod volume) := hf.mul_prod weight_ok
  have hi : Integrable (fun z : (V → ℝ) × (V → ℝ) => p (coordMap C z))
      (volume.prod volume) := ((coord_preserving C).integrable_comp hp.aestronglyMeasurable).mpr hp
  have he : integrateOut C f = fun y => ∫ x, p (coordMap C (y,x)) := by
    funext y
    simp only [integrateOut,coord_apply,p]
  rw [he]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans
    (((coord_preserving C).integral_comp (coordMap C).measurableEmbedding p).trans
      (integral_prod_mul f weight))⟩

theorem integrated_compare {f g : (V → ℝ) → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (r : ℝ)
    (hc : ∀ y, integrateOut C f y ≤ r * integrateOut C g y) :
    (∫ x, f x) ≤ r * ∫ x, g x := by
  obtain ⟨i,h⟩ := integrateOut_ok C hf
  obtain ⟨j,k⟩ := integrateOut_ok C hg
  have hle := integral_mono i (j.const_mul r) hc
  rw [h,integral_const_mul,k,←mul_assoc] at hle
  exact le_of_mul_le_mul_right hle weight_positive

end PeresOne.Network
end
end PartShuffle

section PartRootTail

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ) (C : Finset V)

def PinnedBound (k : V → ℝ) (r : ℝ) :=
  ∀ x : V → ℝ, (∀ j ∈ C, x j = 0) → pair x k ^ 2 ≤ r * (-2 * G.energy univ x)

theorem outside_pair (x k : V → ℝ) :
    pair x (graft C 0 k) = pair (graft C 0 x) k := by
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ C <;> simp [graft,h]

theorem outside_energy (x : V → ℝ) :
    (G.outside C).energy univ x ≤ G.energy univ (graft C 0 x) := by
  apply add_le_add
  · refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num)
    apply sum_le_sum
    intro j _
    by_cases h : j ∈ C
    · simpa [graft,h] using mul_self_nonneg (x j)
    · simp [graft,h]
  · apply le_of_eq
    refine sum_congr rfl ?_
    intro i _
    by_cases hu : G.u i ∈ C <;> by_cases hv : G.v i ∈ C <;> simp [link,outside,graft,hu,hv]

theorem test_outside {k : V → ℝ} {r : ℝ} (hr : 0 ≤ r) (ht : G.PinnedBound C k r) :
    (G.outside C).TestBound (graft C 0 k) r := by
  intro x
  rw [outside_pair]
  exact (ht _ (fun i hi => by simp [graft,hi])).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left (G.outside_energy C x)
      (by norm_num)) hr)

omit [DecidableEq V] in
theorem measurable_bad (k : V → ℝ) (a : ℝ) : MeasurableSet (bad k a) := by
  apply (isClosed_le _ continuous_const).measurableSet
  unfold pair
  fun_prop

theorem compare_bad_point (hb : ∀ i, 0 ≤ b i) {k : V → ℝ} (hk : ∀ j, 0 ≤ k j) (a : ℝ) (x : V → ℝ) :
    (bad k a).indicator (G.rootDensity b C) x ≤
      (bad (graft C 0 k) a).indicator (G.rootDensity b C) x := by
  by_cases hz : G.rootDensity b C x = 0
  · simp [Set.indicator,hz]
  have hm : pair x (graft C 0 k) ≤ pair x k := by
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ C
    · have hp : 0 ≤ x i := (mem_filter.mp ((G.on_root b hz) hi)).2
      simpa only [graft,hi,ite_true,Pi.zero_apply,mul_zero] using mul_nonneg hp (hk i)
    · simp [graft,hi]
  by_cases hx : x ∈ bad k a
  · have hy : x ∈ bad (graft C 0 k) a := hm.trans hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun z _ => G.root_nonneg b hb C z) x

theorem integrateOut_density (y : V → ℝ) :
    integrateOut C (G.rootDensity b C) y =
      (G.coreWeight b C y * weight y) * ∫ x, (G.outside C).damp (G.price b C y) x := by
  unfold integrateOut
  simp_rw [graft_factor]
  rw [integral_const_mul]

theorem integrateOut_bad (k : V → ℝ) (a : ℝ) (y : V → ℝ) :
    integrateOut C ((bad (graft C 0 k) a).indicator (G.rootDensity b C)) y =
      (G.coreWeight b C y * weight y) *
      ∫ x in bad (graft C 0 k) a, (G.outside C).damp (G.price b C y) x := by
  have he (x : V → ℝ) :
      pair (graft C y x) (graft C 0 k) = pair x (graft C 0 k) := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ C <;> simp [graft,hj]
  rw [← integral_indicator (measurable_bad _ _), ← integral_const_mul]
  unfold integrateOut
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hi : graft C y x ∈ bad (graft C 0 k) a ↔ x ∈ bad (graft C 0 k) a := by
    change pair (graft C y x) (graft C 0 k) ≤ -a ↔ pair x (graft C 0 k) ≤ -a
    rw [he]
  by_cases hx : x ∈ bad (graft C 0 k) a
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hi.mpr hx)]
    exact G.graft_factor b C y x
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (hi.not.mpr hx),zero_mul,mul_zero]

theorem root_tail {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    {k : V → ℝ} (hk : ∀ j, 0 ≤ k j) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (ht : G.PinnedBound C k r) :
    (∫ x in bad k a, G.rootDensity b C x) ≤
      Real.exp (-(a^2)/(2*r)) * ∫ x, G.rootDensity b C x := by
  have hf := G.root_ok b h hb C
  have hf' := hf.indicator (measurable_bad (graft C 0 k) a)
  rw [← integral_indicator (measurable_bad _ _)]
  refine (integral_mono (hf.indicator (measurable_bad _ _)) hf'
    (G.compare_bad_point b C hb hk a)).trans ?_
  apply integrated_compare C hf' hf
  intro y
  rw [integrateOut_bad, integrateOut_density,mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (G.core_nonneg b hb C y) (Real.exp_pos _).le)
  exact (G.outside C).gaussian_tail (G.safe_outside C h) (G.price_nonneg b C hb y)
    (fun j => ite_nonneg le_rfl (hk j)) hr ha (G.test_outside C hr.le ht)

end PeresOne.Network
end
end PartRootTail
end ArchiveRootEstimate

section ArchiveComparison
section PartKernels

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J]

structure Windows (J V : Type*) where
  sites : J → Finset V
  k : J → V → ℝ
  a : J → ℝ
  r : J → ℝ
  k_nonneg : ∀ j i, 0 ≤ k j i
  a_pos : ∀ j, 0 < a j
  r_pos : ∀ j, 0 < r j

variable (G : Network I V) (b : V → ℝ) (W : Windows J V) (D : Set (Finset V))

def CapacityTests : Prop :=
  ∀ S ∈ D, ∀ i ∈ S, ∀ j : J, i ∈ W.sites j → G.PinnedBound S (W.k j) (W.r j)

def Windows.loss := ∑ j, Real.exp (-((W.a j)^2)/(2 * W.r j))

open scoped Classical in
def Windows.good (x : V → ℝ) : Finset V :=
  univ.filter (fun i => ∀ j, i ∈ W.sites j → -(W.a j) < pair x (W.k j))

theorem Windows.mem_good (x : V → ℝ) (i : V) :
    i ∈ W.good x ↔ ∀ j, i ∈ W.sites j → -(W.a j) < pair x (W.k j) := by
  classical
  simp [Windows.good]

theorem Windows.good_meas (S : Finset V) :
    MeasurableSet {x | W.good x = S} := by
  simp_rw [Finset.ext_iff, W.mem_good, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iff _ (MeasurableSet.const _)
  simp_rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply (isOpen_lt continuous_const _).measurableSet
  unfold pair
  fun_prop

def windowMass (S : Finset V) :=
  ∫ x, if W.good x = S then G.density b univ x else 0

def windowLaw := normalized (G.windowMass b W)

theorem windowMass_ok {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Finset V) :
    Integrable (fun x => if W.good x = S then G.density b univ x else 0) volume := by
  refine ((G.density_integrable b h hb univ).indicator (W.good_meas S)).congr
    (Filter.Eventually.of_forall ?_)
  intro x
  by_cases hx : W.good x = S <;> simp [hx]

theorem window_test {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (f : Mass V) :
    ∑ S, G.windowMass b W S * f S = ∫ x, G.density b univ x * f (W.good x) := by
  have he := integral_finsetSum univ fun S _ => (G.windowMass_ok b W h hb S).mul_const (f S)
  unfold windowMass
  simp_rw [←integral_mul_const]
  simpa only [ite_mul, zero_mul, sum_ite_eq,mem_univ,ite_true] using he.symm

theorem window_total {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    below (G.windowMass b W) univ = ∫ x, G.density b univ x := by
  simpa [below_univ] using G.window_test b W h hb (fun _ => 1)

theorem total_pos {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    0 < ∫ x, G.density b univ x := by
  rw [← G.cells_total b h hb]
  exact G.cells_pos b h hb

theorem windowLaw_total {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) :
    ∑ S, G.windowLaw b W S = 1 := by
  rw [←below_univ,windowLaw,below_normalized,G.window_total b W h hb,
    div_self (G.total_pos b h hb).ne']

theorem windowLaw_nonneg (S : Finset V) : 0 ≤ G.windowLaw b W S := by
  apply normalized_nonneg
  intro T
  apply integral_nonneg
  intro x
  exact ite_nonneg (Real.exp_pos _).le le_rfl

theorem root_test_ok {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (C : Finset V) (f : Mass V) :
    Integrable (fun x => G.rootDensity b C x * f (W.good x)) volume := by
  have he (S : Finset V) :
      Integrable (fun x => if W.good x = S then G.rootDensity b C x else 0) volume := by
    refine ((G.root_ok b h hb C).indicator (W.good_meas S)).congr
      (Filter.Eventually.of_forall ?_)
    intro x
    by_cases hx : W.good x = S <;> simp [hx]
  have hh := integrable_finsetSum univ fun S _ => (he S).mul_const (f S)
  simpa only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using hh

open scoped Classical in
def failure (C : Finset V) (j : J) :=
  if G.PinnedBound C (W.k j) (W.r j) then bad (W.k j) (W.a j) else ∅

omit [Fintype J] in
theorem failure_meas (C : Finset V) (j : J) : MeasurableSet (G.failure W C j) := by
  unfold failure
  split
  · exact measurable_bad _ _
  · exact MeasurableSet.empty

omit [Fintype J] in
theorem failure_integral {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (C : Finset V) (j : J) :
    (∫ x, (G.failure W C j).indicator (G.rootDensity b C) x) ≤
      Real.exp (-((W.a j)^2)/(2*W.r j)) * ∫ x, G.rootDensity b C x := by
  rw [integral_indicator (G.failure_meas W C j)]
  unfold failure
  split
  · next ht =>
    exact G.root_tail b C h hb (W.k_nonneg j) (W.r_pos j) (W.a_pos j) ht
  · rw [setIntegral_empty]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg (G.root_nonneg b hb C))

theorem failure_union {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i) (C : Finset V) :
    (∫ x, ∑ j, (G.failure W C j).indicator (G.rootDensity b C) x) ≤
      W.loss * ∫ x, G.rootDensity b C x := by
  rw [integral_finsetSum _ (fun j _ => (G.root_ok b h hb C).indicator (G.failure_meas W C j)),
    Windows.loss,sum_mul]
  exact sum_le_sum fun j _ => G.failure_integral b W h hb C j

end PeresOne.Network
end
end PartKernels

section PartMatched

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] (G : Network I V) (b : V → ℝ) (W : Windows J V) (D : Set (Finset V))

    (R : Finset V → Finset V → Prop)

def matchesPair (S T : Finset V) : Prop :=
  ∃ A ∈ D, ∃ B ∈ D, A ⊆ S ∧ B ⊆ T ∧ (R A B ∨ R B A)

open scoped Classical in
def matched (S T : Finset V) : ℝ :=
  if matchesPair D R S T then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem matched_mono {S T S' T' : Finset V} (h : S ⊆ S') (g : T ⊆ T') :
    matched D R S T ≤ matched D R S' T' := by
  classical
  unfold matched
  split
  · next hw =>
    obtain ⟨A,hA,B,hB,ha,hb,hr⟩ := hw
    have H : matchesPair D R S' T' := ⟨A,hA,B,hB,ha.trans h,hb.trans g,hr⟩
    rw [ite_eq_left H]
  · split <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem matched_comm (S T : Finset V) : matched D R S T = matched D R T S := by
  have hm (U V' : Finset V) : matchesPair D R U V' → matchesPair D R V' U := by
    rintro ⟨A,hA,B,hB,ha,hb,hr⟩
    exact ⟨B,hB,A,hA,hb,ha,hr.symm⟩
  unfold matched
  split
  · next h => rw [ite_eq_left (hm S T h)]
  · next h => rw [ite_eq_right (mt (hm T S) h)]

theorem transfer_matched (h : G.CapacityTests W D) (C T : Finset V) (x : V → ℝ)
    (hx : ∀ j, x ∉ G.failure W C j) :
    matched D R C T ≤ matched D R (W.good x) T := by
  classical
  unfold matched
  split
  · next hh =>
    obtain ⟨S,hS,B,hB,hc,ht,hr⟩ := hh
    have he : S ⊆ W.good x := by
      intro i hi
      refine (W.mem_good x i).mpr ?_
      intro j hj
      have hp : G.PinnedBound C (W.k j) (W.r j) := fun y hy =>
        h S hS i hi j hj y (fun z hz => hy z (hc hz))
      apply lt_of_not_ge
      intro hh
      apply hx j
      unfold failure
      rw [ite_eq_left hp]
      exact hh
    rw [ite_eq_left (show matchesPair D R (W.good x) T from ⟨S,hS,B,hB,he,ht,hr⟩)]
  · split <;> norm_num

theorem matched_error (hb : ∀ i, 0 ≤ b i) (h : G.CapacityTests W D)
    (C T : Finset V) (x : V → ℝ) :
    G.rootDensity b C x * matched D R C T ≤
      G.rootDensity b C x * matched D R (W.good x) T +
        ∑ j, (G.failure W C j).indicator (G.rootDensity b C) x := by
  have hn := G.root_nonneg b hb C x
  have hi (j : J) : 0 ≤ (G.failure W C j).indicator (G.rootDensity b C) x :=
    Set.indicator_nonneg (fun y _ => G.root_nonneg b hb C y) x
  by_cases hx : ∀ j, x ∉ G.failure W C j
  · exact (mul_le_mul_of_nonneg_left (G.transfer_matched W D R h C T x hx) hn).trans
      (le_add_of_nonneg_right (sum_nonneg fun j _ => hi j))
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  have hsum := single_le_sum (fun i _ => hi i) (mem_univ j)
  rw [Set.indicator_of_mem hj] at hsum
  have h1 : matched D R C T ≤ 1 := by unfold matched; split <;> norm_num
  have h2 : 0 ≤ matched D R (W.good x) T := by unfold matched; split <;> norm_num
  exact ((mul_le_of_le_one_right hn h1).trans hsum).trans (le_add_of_nonneg_left (mul_nonneg hn h2))

theorem root_expectation {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) (C T : Finset V) :
    (∫ x, G.rootDensity b C x) * matched D R C T ≤
      (∫ x, G.rootDensity b C x * matched D R (W.good x) T) +
      W.loss * ∫ x, G.rootDensity b C x := by
  have hf := G.root_ok b h hb C
  have hg := G.root_test_ok b W h hb C (fun S => matched D R S T)
  have hu := integrable_finsetSum univ fun j _ => hf.indicator (G.failure_meas W C j)
  rw [← integral_mul_const]
  refine le_trans (integral_mono (hf.mul_const _) (hg.add hu)
    (G.matched_error b W D R hb ht C T)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hg hu]
  exact add_le_add le_rfl (G.failure_union b W h hb C)

theorem root_average {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) (T : Finset V) :
    (∑ C, roots G.graph (G.bonds b) C * matched D R C T) ≤
    (∑ S, G.windowLaw b W S * matched D R S T) + W.loss := by
  have hr := sum_le_sum (s := univ) (fun C _ => G.root_expectation b W D R h hb ht C T)
  rw [sum_add_distrib,←mul_sum,
    ←integral_finsetSum _ (fun C _ => G.root_test_ok b W h hb C (fun S => matched D R S T)),
    ←integral_finsetSum _ (fun C _ => G.root_ok b h hb C)] at hr
  simp_rw [←sum_mul, G.sum_roots] at hr
  have hp := G.total_pos b h hb
  simp_rw [G.roots_eq b h hb, windowLaw, normalized, G.window_total b W h hb, div_mul_eq_mul_div]
  rw [←sum_div,←sum_div,G.window_test b W h hb (fun S => matched D R S T)]
  exact (div_le_div_of_nonneg_right hr hp.le).trans_eq
    (by rw [add_div,mul_div_cancel_right₀ _ hp.ne'])

theorem window_one_color {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) (T : Finset V) :
    (∑ C, G.visited b C * matched D R C T) ≤
    (∑ S, G.windowLaw b W S * matched D R S T) + W.loss := by
  refine le_trans ?_ (G.root_average b W D R h hb ht T)
  rw [visited,roots_test, roots_test]
  exact G.finite_comparison b h hb _ (fun _ _ hs =>
    matched_mono D R (G.graph.root_mono hs) (Subset.refl T))

def jointly (D : Set (Finset V)) (R : Finset V → Finset V → Prop) (p q : Mass V) :=
  ∑ T, q T * (∑ S, p S * matched D R S T)

omit [DecidableEq V] in
theorem jointly_comm (p q : Mass V) : jointly D R p q = jointly D R q p := by
  unfold jointly
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  rw [matched_comm D R,mul_left_comm]

theorem jointly_one {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) {q : Mass V} (qn : ∀ T, 0 ≤ q T) (qt : ∑ T, q T = 1) :
    jointly D R (G.visited b) q ≤ jointly D R (G.windowLaw b W) q + W.loss := by
  have hle := sum_le_sum (s := univ) (fun T _ =>
    mul_le_mul_of_nonneg_left (G.window_one_color b W D R h hb ht T) (qn T))
  simp only [mul_add,sum_add_distrib,←sum_mul,qt,one_mul] at hle
  exact hle

theorem matched_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) :
    jointly D R (G.visited b) (G.visited b) ≤
      jointly D R (G.windowLaw b W) (G.windowLaw b W) + 2 * W.loss := by
  have h1 := G.jointly_one b W D R h hb ht (G.visited_nonneg b h hb)
    (by rw [←below_univ,G.visited_total])
  have h2 := G.jointly_one b W D R h hb ht (G.windowLaw_nonneg b W) (G.windowLaw_total b W h hb)
  rw [jointly_comm D R (G.windowLaw b W)] at h1
  linarith only [h1,h2]

theorem jointly_self (p : Mass V) : jointly D Eq p p = together D p := by
  unfold jointly together
  refine sum_congr rfl fun S _ => ?_
  apply congrArg (_ * ·)
  refine sum_congr rfl fun T _ => ?_
  apply congrArg (_ * ·)
  have hh : matchesPair D Eq T S ↔ ∃ C ∈ D, C ⊆ S ∩ T := by
    constructor
    · rintro ⟨A,hA,B,hB,hT,hS,hr⟩
      have he : A = B := hr.elim id Eq.symm
      subst B
      exact ⟨A,hA,subset_inter hS hT⟩
    · rintro ⟨C,hC,hsub⟩
      exact ⟨C,hC,C,hC,hsub.trans inter_subset_right,hsub.trans inter_subset_left,Or.inl rfl⟩
  unfold matched witness
  split
  · next h => rw [ite_eq_left (hh.mp h)]
  · next h => rw [ite_eq_right (mt hh.mpr h)]

theorem smoothed_comparison {θ : ℝ} (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (ht : G.CapacityTests W D) :
    together D (G.visited b) ≤ together D (G.windowLaw b W) + 2 * W.loss := by
  simpa only [jointly_self] using G.matched_comparison b W D Eq h hb ht

end PeresOne.Network
end
end PartMatched
end ArchiveComparison

section ArchiveTrials
section PartCloudTrials

noncomputable section
open Finset
namespace PeresOne
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem dust_single (r : E → ℝ) (e : E) :
    Real.exp (-(∑ x, r x)) * r e ≤ dust r {e} := by
  unfold dust chooseMass noEdge
  rw [prod_singleton,←Real.exp_sum,sum_neg_distrib]
  have he : (∑ x, r x) = (∑ x ∈ univ \ {e}, r x) + r e := by
    simp
  rw [he,neg_add,Real.exp_add,mul_assoc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r e)) (Real.exp_pos (-(r e))).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith only [h]

theorem single_cloud {r : Mass E} (hr : ∀ S, 0 ≤ r S) (S : Finset E) :
    Real.exp (-(∑ x, r x)) * r S ≤ cloud r S := by
  refine (dust_single r S).trans ?_
  unfold cloud
  have he : combineSupports {S} = S := by simp [combineSupports]
  have hh := single_le_sum (f := fun C => if combineSupports C = S then dust r C else 0)
    (fun C _ => ite_nonneg (dust_nonneg hr C) le_rfl) (mem_univ {S})
  simpa only [he,ite_true] using hh

def two (p : Mass E) (f : Finset E → Finset E → ℝ) :=
  ∑ S, p S * ∑ T, p T * f S T

variable {p q : Mass E} {f : Finset E → Finset E → ℝ}

omit [DecidableEq E] in
theorem two_nonneg (hp : ∀ S, 0 ≤ p S) (hf : ∀ S T, 0 ≤ f S T) : 0 ≤ two p f :=
  sum_nonneg fun S _ => mul_nonneg (hp S) (sum_nonneg fun T _ => mul_nonneg (hp T) (hf S T))

omit [DecidableEq E] in
theorem two_mono (hp : ∀ S, 0 ≤ p S) (hq : ∀ S, p S ≤ q S) (hf : ∀ S T, 0 ≤ f S T) :
    two p f ≤ two q f := by
  apply sum_le_sum
  intro S _
  refine mul_le_mul (hq S) (sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_right (hq T) (hf S T)) ?_ ((hp S).trans (hq S))
  exact sum_nonneg fun T _ => mul_nonneg (hp T) (hf S T)

omit [DecidableEq E] in
theorem two_scale (p : Mass E) (a : ℝ) (f : Finset E → Finset E → ℝ) :
    two (fun S => a * p S) f = a^2 * two p f := by
  unfold two
  simp only [mul_sum]
  exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring

theorem two_compl (p : Mass E) (hp : below p univ = 1) (f : Finset E → Finset E → ℝ) :
    two p (fun S T => 1 - f S T) = 1 - two p f := by
  rw [below_univ] at hp
  simp only [two,mul_sub,mul_one,sum_sub_distrib,hp]

theorem two_lower {r : Mass E} (hr : ∀ S, 0 ≤ r S) {C : ℝ}
    (hC : (∑ x, r x) ≤ C) (hf : ∀ S T, 0 ≤ f S T) :
    Real.exp (-C)^2 * two r f ≤ two (cloud r) f := by
  rw [←two_scale]
  apply two_mono (fun S => mul_nonneg (Real.exp_pos _).le (hr S)) _ hf
  exact fun S => (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hC)) (hr S)).trans (single_cloud hr S)

theorem two_joined_le (hp : ∀ S, 0 ≤ p S) (hq : ∀ S, 0 ≤ q S)
    (hu : ∀ S T S' T', f (S ∪ S') (T ∪ T') ≤ f S T * f S' T') :
    two (joined p q) f ≤ two p f * two q f := by
  unfold two
  rw [joined_test p q (fun U => ∑ T, joined p q T * f U T)]
  simp_rw [fun U => joined_test p q (f U)]
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun S' _ => ?_
  calc
    _ ≤ p S * q S' * ∑ T, ∑ T', p T * q T' * (f S T * f S' T') := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp S) (hq S'))
      exact sum_le_sum fun T _ => sum_le_sum fun T' _ =>
        mul_le_mul_of_nonneg_left (hu S T S' T') (mul_nonneg (hp T) (hq T'))
    _ = _ := by
      rw [mul_mul_mul_comm (p S) (∑ T, p T * f S T) (q S')]
      apply congrArg (p S * q S' * ·)
      rw [sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun T _ => sum_congr rfl fun T' _ => by ring

end PeresOne
end
end PartCloudTrials

section PartAmplify

noncomputable section
open Finset
namespace PeresOne
variable {E : Type*} [Fintype E] [DecidableEq E]

structure Increasing (f : Finset E → Finset E → ℝ) : Prop where
  binary : ∀ S T, f S T = 0 ∨ f S T = 1
  mono : ∀ {S T S' T'}, S ⊆ S' → T ⊆ T' → f S T ≤ f S' T'

variable {f : Finset E → Finset E → ℝ} (h : Increasing f) {r : Mass E}

include h in
omit [Fintype E] [DecidableEq E] in
theorem Increasing.nonneg (S T : Finset E) : 0 ≤ f S T := by
  rcases h.binary S T with he|he <;> norm_num [he]

include h in
omit [Fintype E] in
theorem Increasing.miss (S T S' T' : Finset E) :
    1 - f (S ∪ S') (T ∪ T') ≤ (1 - f S T) * (1 - f S' T') := by
  have h1 : f S T ≤ f (S ∪ S') (T ∪ T') := h.mono subset_union_left subset_union_left
  have h2 : f S' T' ≤ f (S ∪ S') (T ∪ T') := h.mono subset_union_right subset_union_right
  rcases h.binary S T with he|he <;> rcases h.binary S' T' with hh|hh <;>
    rw [he,hh] <;> linarith

include h in
omit [DecidableEq E] in
theorem Increasing.precedes {p q : Mass E} (hp : ∀ S, 0 ≤ p S) (hq : ∀ S, 0 ≤ q S)
    (hpq : Precedes p q) : two p f ≤ two q f :=
  hpq.pair hpq hp hq f (fun T _ _ h' => h.mono h' (Subset.refl T))
    (fun S _ _ h' => h.mono (Subset.refl S) h')

include h in
theorem Increasing.joined_fail {p q : Mass E} (hp : ∀ S, 0 ≤ p S) (hq : ∀ S, 0 ≤ q S)
    (ht : below p univ = 1) (hu : below q univ = 1) :
    1 - two (joined p q) f ≤ (1 - two p f) * (1 - two q f) := by
  have hh : below (joined p q) univ = 1 := by rw [joined_below,ht,hu,one_mul]
  rw [←two_compl _ hh,←two_compl _ ht,←two_compl _ hu]
  exact two_joined_le hp hq (f := fun S T => 1 - f S T) h.miss

omit [Fintype E] [DecidableEq E] in
theorem copies_nonneg (hr : ∀ S, 0 ≤ r S) (k : ℕ) (S : Finset E) :
    0 ≤ (k • r) S := by
  simp only [Pi.smul_apply,nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (hr S)

include h in
theorem Increasing.repeat_le (hr : ∀ S, 0 ≤ r S) {p : ℝ}
    (hp : p ≤ two (cloud r) f) (hp1 : p ≤ 1) (k : ℕ) :
    1 - two (cloud (k • r)) f ≤ (1-p)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact sub_le_self _ (two_nonneg (cloud_nonneg (copies_nonneg hr 0)) h.nonneg)
  | succ k ih =>
    have hj := h.joined_fail (cloud_nonneg (copies_nonneg hr k)) (cloud_nonneg hr)
      (cloud_total _) (cloud_total _)
    rw [succ_nsmul,cloud_add,pow_succ]
    have hl : 0 ≤ 1 - two (cloud r) f := by
      rw [← two_compl _ (cloud_total _)]
      apply two_nonneg (cloud_nonneg hr)
      intro S T
      rcases h.binary S T with he|he <;> rw [he] <;> norm_num
    exact hj.trans (mul_le_mul ih (sub_le_sub_left hp _) hl
      (pow_nonneg (sub_nonneg.mpr hp1) k))

theorem amplify (h : Increasing f) {k : ℕ} {R : Mass E} (hr : ∀ S, 0 ≤ r S)
    (hb : ∀ S, (k • r) S ≤ R S) {C p : ℝ} (hC : (∑ S, r S) ≤ C)
    (hp : p ≤ two r f) (hp1 : Real.exp (-C)^2 * p ≤ 1) :
    1 - two (cloud R) f ≤ (1 - Real.exp (-C)^2 * p)^k := by
  have ht := copies_nonneg hr k
  have H := h.precedes (cloud_nonneg ht) (cloud_nonneg fun S => (ht S).trans (hb S))
    (cloud_mono ht hb)
  exact (sub_le_sub_left H _).trans (h.repeat_le hr
    ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans (two_lower hr hC h.nonneg)) hp1 k)

end PeresOne
end
end PartAmplify

section PartScaling

noncomputable section
open Finset Filter Topology
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

theorem path_scale (s : ℝ) (n : ℕ) (x : V) (S : Masks I V) :
    G.paths (fun j => s * b j) n x S = s * G.paths b n x S := by
  induction n generalizing x S with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,paths]
    unfold advance
    have hh (i : Sum I V) (y : V) : prefixEdge i (G.paths (fun j => s*b j) n y) S =
        s * prefixEdge i (G.paths b n y) S := by
      simp only [prefixEdge,ih,mul_sum,mul_ite,mul_zero]
    rw [mul_add,mul_sum]
    apply congrArg₂ (· + ·)
    · rw [mul_ite,mul_zero]
    apply sum_congr rfl
    intro i _
    simp only [hh,mul_left_comm s (G.c i),mul_add,mul_ite,mul_zero]

theorem green_scale {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    {s : ℝ} (hs : 0 ≤ s) (x : V) (S : Masks I V) :
    G.green (fun j => s*b j) x S = s * G.green b x S := by
  have hh := G.paths_tendsto (fun j => s*b j) h (fun j => mul_nonneg hs (hb j)) x S
  simp_rw [G.path_scale] at hh
  exact tendsto_nhds_unique hh ((G.paths_tendsto b h hb x S).const_mul s)

theorem mean_scale {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    {s : ℝ} (hs : 0 ≤ s) (A : Masks I V) (x : V) :
    G.mean (fun j => s*b j) A x = s * G.mean b A x := by
  simp only [mean,below,G.green_scale b h hb hs,mul_sum]

theorem rate_scale {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    {s : ℝ} (hs : 0 ≤ s) (S : Masks I V) :
    G.rates (fun j => s*b j) S = s^2 * G.rates b S := by
  unfold rates closePaths
  rw [←mul_div_assoc,mul_sum]
  apply congrArg (· / (2:ℝ))
  refine sum_congr rfl fun j _ => ?_
  have he : prefixEdge (Sum.inr j) (G.green (fun j => s*b j) j) S =
      s * prefixEdge (Sum.inr j) (G.green b j) S := by
    simp only [prefixEdge,G.green_scale b h hb hs,mul_sum,mul_ite,mul_zero]
  rw [he]
  ring

variable (D : Set (Finset V)) (R : Finset V → Finset V → Prop)
def edgeMatch (S T : Masks I V) := matched D R (G.graph.root T) (G.graph.root S)

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem edgeMatch_increasing : Increasing (G.edgeMatch D R) where
  binary := by
    intro S T
    unfold edgeMatch matched
    split <;> simp
  mono := fun h g => matched_mono D R (G.graph.root_mono g) (G.graph.root_mono h)

theorem edgeMatch_eq :
    jointly D R (G.visited b) (G.visited b) = two (cloud (G.rates b)) (G.edgeMatch D R) := by
  unfold jointly visited
  rw [roots_test G.graph _ (fun T => ∑ S, roots G.graph (cloud (G.rates b)) S * matched D R S T)]
  exact sum_congr rfl fun S _ => congrArg (cloud (G.rates b) S * ·)
    (roots_test G.graph _ (fun T => matched D R T (G.graph.root S)))

theorem repeat_sources {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (k : ℕ) {r : Mass (Sum I V)} (hr : ∀ S, 0 ≤ r S) (hr' : ∀ S, r S ≤ G.rates b S)
    {C p : ℝ} (hC : (∑ S, r S) ≤ C)
    (hp : p ≤ two r (G.edgeMatch D R)) (hp1 : Real.exp (-C)^2 * p ≤ 1) :
    let u := G.visited (fun j => Real.sqrt k * b j)
    1 - jointly D R u u ≤ (1 - Real.exp (-C)^2 * p)^k := by
  dsimp only
  rw [edgeMatch_eq]
  apply amplify (G.edgeMatch_increasing D R) hr _ hC hp hp1
  intro S
  rw [G.rate_scale b h hb (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    Pi.smul_apply,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hr' S) (Nat.cast_nonneg _)

end PeresOne.Network
end
end PartScaling
end ArchiveTrials

section ArchiveEnergy
section PartOscillation

noncomputable section
open Finset MeasureTheory
namespace PeresOne.Network

def spanI (a b : ℝ) := Set.Ioc (min a b) (max a b)

theorem spanI_real (a b : ℝ) : volume.real (spanI a b) = |a-b| := by
  rw [spanI,Real.volume_real_Ioc]
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,max_eq_left (sub_nonneg.mpr h),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h,max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem spanI_cut (a b t : ℝ) : t ∉ spanI a b ↔ (a < t ↔ b < t) := by
  simp only [spanI,Set.mem_Ioc,min_lt_iff,max_lt_iff,←not_lt]
  tauto

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V)

def Joins (E : Finset I) (p q : V) : Prop :=
  ∀ R : V → Prop, (∀ i ∈ E, R (G.u i) ↔ R (G.v i)) → (R p ↔ R q)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem oscillation {E : Finset I} {p q : V} (hc : G.Joins E p q) (x : V → ℝ) :
    |x p - x q| ≤ ∑ i ∈ E, |x (G.u i) - x (G.v i)| := by
  let A : I → Set ℝ := fun i => spanI (x (G.u i)) (x (G.v i))
  have hcov : spanI (x p) (x q) ⊆ ⋃ i ∈ E, A i := by
    intro t ht
    by_contra hh
    apply (spanI_cut _ _ _).mpr (hc (fun z => x z < t) ?_) ht
    intro i hi
    exact (spanI_cut _ _ _).mp fun h => hh (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
  have hfin : volume (⋃ i ∈ E, A i) < ⊤ := by
    apply measure_biUnion_lt_top E.finite_toSet
    intro i _
    unfold A
    rw [spanI,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  rw [←spanI_real]
  refine (measureReal_mono hcov hfin.ne).trans ((measureReal_biUnion_finset_le E A).trans_eq ?_)
  exact sum_congr rfl fun i _ => spanI_real _ _

theorem dirichlet_le {θ : ℝ} (h : G.Safe θ) (x : V → ℝ) :
    (∑ i, G.c i * (x (G.u i) - x (G.v i))^2) ≤ -2 * G.energy univ x := by
  let y (j : V) := (x j)^2
  have hrow : pair y (G.step univ (fun _ => 1)) ≤ pair x x := by
    apply sum_le_sum
    intro j _
    dsimp [y]
    rw [←sq (x j)]
    exact mul_le_of_le_one_right (sq_nonneg _) ((h.2 j).trans h.1.le)
  have he : (∑ i, G.c i * (x (G.u i) - x (G.v i))^2) =
      pair y (G.step univ (fun _ => 1)) -
        2 * ∑ i, G.link univ i * (x (G.u i) * x (G.v i)) := by
    rw [pair_step,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [link,mem_univ,ite_true,y]
    ring
  rw [he,energy]
  linarith only [hrow]

theorem energy_nonneg {θ : ℝ} (h : G.Safe θ) (x : V → ℝ) :
    0 ≤ -2 * G.energy univ x :=
  (sum_nonneg (fun i _ => mul_nonneg (G.nonneg i) (sq_nonneg _))).trans (G.dirichlet_le h x)

end PeresOne.Network
end
end PartOscillation

section PartContours

noncomputable section
open Finset
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (S : Finset V) (k : V → ℝ) (c₀ : ℝ)

structure Contours where
  levels : Finset ℕ
  vertices : ℕ → Finset V
  edges : ℕ → Finset I
  vdisj : (↑levels : Set ℕ).PairwiseDisjoint vertices
  edisj : (↑levels : Set ℕ).PairwiseDisjoint edges
  cover : ∀ j, j ∉ S → k j ≠ 0 → j ∈ levels.biUnion vertices
  pin : ∀ l ∈ levels, ∀ j ∈ vertices l, ∃ q ∈ S, G.Joins (edges l) j q
  lower : ∀ l ∈ levels, ∀ i ∈ edges l, c₀ ≤ G.c i

variable {G S k c₀} (F : G.Contours S k c₀)

def Contours.mass (l : ℕ) := ∑ j ∈ F.vertices l, k j

def Contours.cost := ∑ l ∈ F.levels, ((F.edges l).card : ℝ) * F.mass l ^ 2

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem Contours.cost_nonneg : 0 ≤ F.cost :=
  sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

omit [Fintype I] [DecidableEq I] in
theorem Contours.contour_sum (hk : ∀ j, 0 ≤ k j)
    (x : V → ℝ) (hx : ∀ j ∈ S, x j = 0) :
    |pair x k| ≤ ∑ l ∈ F.levels, ∑ i ∈ F.edges l, F.mass l * |x (G.u i) - x (G.v i)| := by
  have he : ∑ j ∈ F.levels.biUnion F.vertices, x j * k j = pair x k := by
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    by_cases hs : j ∈ S
    · rw [hx j hs,zero_mul]
    · rw [show k j = 0 from by_contra fun h => hj (F.cover j hs h),mul_zero]
  rw [←he,sum_biUnion F.vdisj]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [← mul_sum,Contours.mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨q,hq,hc⟩ := F.pin l hl j hj
  have hh := G.oscillation hc x
  rw [hx q hq, sub_zero] at hh
  rw [abs_mul,abs_of_nonneg (hk j),mul_comm |x j|]
  exact mul_le_mul_of_nonneg_left hh (hk j)

omit [Fintype I] [DecidableEq I] in
theorem Contours.square (hk : ∀ j, 0 ≤ k j)
    (x : V → ℝ) (hx : ∀ j ∈ S, x j = 0) :
    pair x k ^ 2 ≤ F.cost * ∑ l ∈ F.levels, ∑ i ∈ F.edges l, (x (G.u i) - x (G.v i))^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (F.levels.sigma (fun l => F.edges l))
    (fun li => F.mass li.1) (fun li => |x (G.u li.2) - x (G.v li.2)|)
  simp only [sum_sigma,sum_const,nsmul_eq_mul,sq_abs] at hc
  have hh := pow_le_pow_left₀ (abs_nonneg _) (F.contour_sum hk x hx) 2
  rw [sq_abs] at hh
  exact hh.trans hc

theorem Contours.edge_le {θ : ℝ} (h : G.Safe θ) (x : V → ℝ) :
    c₀ * (∑ l ∈ F.levels, ∑ i ∈ F.edges l, (x (G.u i) - x (G.v i))^2) ≤
      -2 * G.energy univ x := by
  refine le_trans ?_ (G.dirichlet_le h x)
  rw [←sum_biUnion F.edisj,mul_sum]
  refine le_trans (b := ∑ i ∈ F.levels.biUnion F.edges,
    G.c i * (x (G.u i) - x (G.v i))^2) (sum_le_sum fun i hi => ?_) ?_
  · obtain ⟨l,hl,hi⟩ := mem_biUnion.mp hi
    exact mul_le_mul_of_nonneg_right (F.lower l hl i hi) (sq_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (G.nonneg i) (sq_nonneg _))

include F in
theorem Contours.pinned {θ r : ℝ} (h : G.Safe θ) (hc : 0 < c₀) (hk : ∀ j, 0 ≤ k j)
    (hr : F.cost ≤ r * c₀) : G.PinnedBound S k r := by
  intro x hx
  refine (F.square hk x hx).trans ?_
  have hr' := nonneg_of_mul_nonneg_left (F.cost_nonneg.trans hr) hc
  refine le_trans (mul_le_mul_of_nonneg_right hr
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.edge_le h x) hr'

end PeresOne.Network
end
end PartContours

section PartDyadic

noncomputable section
open Finset
namespace PeresOne.Network

theorem prefix_double (a : ℕ → ℝ) (n : ℕ) (hn : ∀ i, 0 ≤ a i)
    (hs : ∀ i, 2 * a i ≤ a (i+1)) :
    ∑ i ∈ range n, a i ≤ a n := by
  induction n with
  | zero => simpa using hn 0
  | succ n ih => rw [sum_range_succ]; linarith only [ih,hs n]

theorem active_double (a w : ℕ → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ i, 0 ≤ a i) (hs : ∀ i, 2 * a i ≤ a (i+1))
    (hw : ∀ i < n, w i ≤ a i)
    (ha : ∀ i < n, w i ≠ 0 → a i ≤ B) :
    ∑ i ∈ range n, w i ≤ 2 * B := by
  induction n with
  | zero => rw [sum_range_zero]; positivity
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hz : w n = 0
    · rw [hz,add_zero]
      exact ih (fun i hi => hw i (by omega)) (fun i hi => ha i (by omega))
    have hp : ∑ i ∈ range n, w i ≤ a n :=
      (sum_le_sum (fun i hi => hw i (Nat.lt_succ_of_lt (mem_range.mp hi)))).trans
        (prefix_double a n hn hs)
    linarith only [hp,hw n (by omega),ha n (by omega) hz]

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {G : Network I V} {S : Finset V} {k : V → ℝ} {c₀ : ℝ}
    (F : G.Contours S k c₀)

structure Dyadic (n : ℕ) (B Q : ℝ) where
  w : ℕ → V → ℝ
  envelope : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ envelope i
  grow : ∀ i, 2 * envelope i ≤ envelope (i+1)
  bound : ∀ i < n, ∀ j, w i j ≤ envelope i
  mass : ∀ i < n, ∑ j, w i j ≤ Q
  average : ∀ j, (n : ℝ) * k j = ∑ i ∈ range n, w i j
  support : ∀ l ∈ F.levels, ∀ j ∈ F.vertices l, ∀ i < n, w i j ≠ 0 →
    (l : ℝ)^2 * envelope i ≤ B

variable {F} {n : ℕ} {B Q : ℝ} (W : Dyadic F n B Q)

include W in
omit [Fintype I] [DecidableEq I] in
theorem Dyadic.radial (hB : 0 ≤ B) {l : ℕ} (hl : l ∈ F.levels)
    {j : V} (hj : j ∈ F.vertices l) : (l : ℝ)^2 * ((n : ℝ) * k j) ≤ 2 * B := by
  rw [W.average,mul_sum]
  apply active_double (fun i => (l : ℝ)^2 * W.envelope i) _ n hB
  · exact fun i => mul_nonneg (sq_nonneg _) (W.nonneg i)
  · intro i
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (W.grow i) (sq_nonneg _)
  · exact fun i hi => mul_le_mul_of_nonneg_left (W.bound i hi j) (sq_nonneg _)
  · intro i hi hw
    exact W.support l hl j hj i hi fun hz => hw (by rw [hz,mul_zero])

include W in
omit [Fintype I] [DecidableEq I] in
theorem Dyadic.total (hn : 0 < n) : ∑ j, k j ≤ Q := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  rw [mul_sum]
  simp_rw [W.average]
  rw [sum_comm]
  exact (sum_le_sum fun i hi => W.mass i (mem_range.mp hi)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

variable (F) in
def Contours.Short (A : ℝ) :=
  ∀ l ∈ F.levels, ((F.edges l).card : ℝ) * (F.vertices l).card ≤ A * (l : ℝ)^2

omit [Fintype I] [DecidableEq I] in
theorem Contours.total_mass (hk : ∀ j, 0 ≤ k j) :
    ∑ l ∈ F.levels, F.mass l ≤ ∑ j, k j := by
  unfold Contours.mass
  rw [←sum_biUnion F.vdisj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hk j)

include W in
omit [Fintype I] [DecidableEq I] in
theorem Dyadic.edge_mass {A : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : F.Short A)
    {l : ℕ} (hl : l ∈ F.levels) :
    (n : ℝ) * ((F.edges l).card * F.mass l) ≤ 2 * A * B := by
  have hh := sum_le_sum (s := F.vertices l) (fun _ hj => W.radial hB hl hj)
  rw [←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at hh
  by_cases hz : l = 0
  · have hp := h l hl
    rw [hz,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hp
    rcases eq_zero_or_eq_zero_of_mul_eq_zero
      (le_antisymm hp (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) with he|hv
    · rw [hz,he,zero_mul,mul_zero]; positivity
    have he := card_eq_zero.mp (Nat.cast_eq_zero.mp hv)
    rw [Contours.mass,hz,he,sum_empty,mul_zero,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < (l : ℝ)^2 by positivity)
  unfold Contours.mass
  calc
    _ = ((F.edges l).card : ℝ) * ((l : ℝ)^2 * ((n : ℝ) * ∑ j ∈ F.vertices l, k j)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (F.edges l).card)).trans (by
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_right (h l hl) (by positivity : 0 ≤ 2 * B)).trans_eq (by ring))

include W in
omit [Fintype I] [DecidableEq I] in
theorem Dyadic.cost_bound {A : ℝ} (hn : 0 < n) (hk : ∀ j, 0 ≤ k j)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : F.Short A) :
    F.cost ≤ (2 * A * B * Q) / n := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  rw [Contours.cost,sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((F.total_mass hk).trans (W.total hn)) (by positivity : 0 ≤ 2 * A * B))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hw : 0 ≤ F.mass l := sum_nonneg fun i _ => hk i
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (W.edge_mass hA hB h hl) hw)

include W in
theorem Dyadic.pinned {θ A : ℝ} (hs : G.Safe θ) (hc : 0 < c₀)
    (hn : 0 < n) (hk : ∀ j, 0 ≤ k j) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : F.Short A) :
    G.PinnedBound S k ((2 * A * B * Q / c₀) / n) := by
  refine F.pinned hs hc hk ((W.cost_bound hn hk hA hB h).trans_eq ?_)
  field_simp

end PeresOne.Network
end
end PartDyadic
end ArchiveEnergy

section ArchiveSquare
section PartChart

noncomputable section
open Finset
namespace PeresOne.Network

def radius (x y : ℤ) : ℕ := max x.natAbs y.natAbs

def sidePos (l : ℕ) (b : Bool) : ℤ := if b then l else -(l : ℤ)

theorem sidePos_le (l : ℕ) (b : Bool) :
    -(l : ℤ) ≤ sidePos l b ∧ sidePos l b ≤ l := by
  unfold sidePos
  split <;> omega

theorem line_constant (P : ℤ → Prop) {l z : ℤ} (hz : -l ≤ z ∧ z ≤ l)
    (hstep : ∀ i, -l ≤ i → i < l → (P i ↔ P (i+1))) : P z ↔ P l := by
  suffices hh : ∀ n : ℕ, -l ≤ l - n → (P (l-n) ↔ P l) by
    convert hh (l-z).toNat (by omega) using 2; omega
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have he := hstep (l - ↑(n+1)) h (by omega)
    rw [show l - (↑(n+1) : ℤ) + 1 = l - n by omega] at he
    exact he.trans (ih (by omega))

variable {I V : Type*} (G : Network I V)

def Along (i : I) (p q : V) : Prop :=
  (G.u i = p ∧ G.v i = q) ∨ (G.u i = q ∧ G.v i = p)

structure Chart (m : ℕ) (c₀ : ℝ) where
  X : V → ℤ
  Y : V → ℤ
  point : ℤ → ℤ → V
  recover : ∀ j, radius (X j) (Y j) ≤ m → point (X j) (Y j) = j
  coord : ∀ x y, radius x y ≤ m → X (point x y) = x ∧ Y (point x y) = y
  horiz : ℤ → ℤ → I
  vert : ℤ → ℤ → I
  right : ∀ x y, radius x y ≤ m → x < m →
    G.Along (horiz x y) (point x y) (point (x+1) y) ∧ c₀ ≤ G.c (horiz x y)
  up : ∀ x y, radius x y ≤ m → y < m →
    G.Along (vert x y) (point x y) (point x (y+1)) ∧ c₀ ≤ G.c (vert x y)

abbrev Side := Bool × Bool

def fourSides {α : Type*} [DecidableEq α] (t : Finset ℤ) (w : Side → ℤ → α) :=
  univ.biUnion fun b => t.image (w b)

theorem mem_fourSides {α : Type*} [DecidableEq α] {t : Finset ℤ} {w : Side → ℤ → α} {j : α} :
    j ∈ fourSides t w ↔ ∃ b z, z ∈ t ∧ w b z = j := by
  simp only [fourSides,mem_biUnion,mem_univ,true_and,mem_image]

theorem fourSides_card {α : Type*} [DecidableEq α] (t : Finset ℤ) (w : Side → ℤ → α) :
    (fourSides t w).card ≤ 4 * t.card := by
  have he : (univ : Finset Side).card = 4 := by decide
  rw [← he]
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le

namespace Chart
variable {G} {m : ℕ} {c₀ : ℝ} (C : G.Chart m c₀)

def depth (j : V) : ℕ := radius (C.X j) (C.Y j)

def atSide (l : ℕ) (b : Side) (z : ℤ) :=
  if b.1 then C.point z (sidePos l b.2) else C.point (sidePos l b.2) z

def atEdge (l : ℕ) (b : Side) (z : ℤ) :=
  if b.1 then C.horiz z (sidePos l b.2) else C.vert (sidePos l b.2) z

def ringV [DecidableEq V] (l : ℕ) := fourSides (Icc (-(l:ℤ)) l) (C.atSide l)

def ringE [DecidableEq I] (l : ℕ) := fourSides (Ico (-(l:ℤ)) l) (C.atEdge l)

theorem depth_point {x y : ℤ} (h : radius x y ≤ m) :
    C.depth (C.point x y) = radius x y := by
  rw [depth,(C.coord x y h).1,(C.coord x y h).2]

theorem depth_side {l : ℕ} (hl : l ≤ m) (b : Side) {z : ℤ}
    (hz : -(l:ℤ) ≤ z ∧ z ≤ l) : C.depth (C.atSide l b z) = l := by
  unfold atSide sidePos
  split <;> split <;> rw [C.depth_point] <;> unfold radius <;> omega

theorem in_ring [DecidableEq V] {l : ℕ} (hl : l ≤ m) (j : V) :
    j ∈ C.ringV l ↔ C.depth j = l := by
  constructor
  · intro hh
    obtain ⟨b,z,hz,rfl⟩ := mem_fourSides.mp hh
    exact C.depth_side hl b (mem_Icc.mp hz)
  intro hd
  have he := C.recover j (hd.le.trans hl)
  unfold depth radius at hd
  apply mem_fourSides.mpr
  have hx : C.X j ∈ Icc (-(l:ℤ)) l := mem_Icc.mpr (by omega)
  have hy : C.Y j ∈ Icc (-(l:ℤ)) l := mem_Icc.mpr (by omega)
  have hh : C.Y j = l ∨ C.Y j = -(l:ℤ) ∨ C.X j = l ∨ C.X j = -(l:ℤ) := by omega
  rcases hh with hz|hz|hz|hz
  · refine ⟨(true,true),_,hx,?_⟩
    simpa only [atSide,sidePos,ite_true,hz] using he
  · refine ⟨(true,false),_,hx,?_⟩
    simpa [atSide,sidePos,hz] using he
  · refine ⟨(false,true),_,hy,?_⟩
    simpa [atSide,sidePos,hz] using he
  · refine ⟨(false,false),_,hy,?_⟩
    simpa [atSide,sidePos,hz] using he

end Chart
end PeresOne.Network
end
end PartChart

section PartRing

noncomputable section
open Finset
namespace PeresOne.Network.Chart
variable {I V : Type*} {G : Network I V} {m : ℕ} {c₀ : ℝ} (C : G.Chart m c₀)

theorem along_ring {l : ℕ} (hl : l ≤ m) (b : Side) {z : ℤ}
    (hz : -(l:ℤ) ≤ z ∧ z < l) :
    G.Along (C.atEdge l b z) (C.atSide l b z) (C.atSide l b (z+1)) ∧
      c₀ ≤ G.c (C.atEdge l b z) := by
  have hy := sidePos_le l b.2
  by_cases hb : b.1 = true
  · simp only [atEdge,atSide,hb,ite_true]
    exact C.right _ _ (by unfold radius; omega) (by omega)
  · simp only [atEdge,atSide,hb]
    exact C.up _ _ (by unfold radius; omega) (by omega)

variable [DecidableEq I] [DecidableEq V]

omit [DecidableEq V] in
theorem ring_edge_data {l : ℕ} (hl : l ≤ m) {i : I} (hi : i ∈ C.ringE l) :
    C.depth (G.u i) = l ∧ c₀ ≤ G.c i := by
  obtain ⟨b,z,hz,rfl⟩ := mem_fourSides.mp hi
  replace hz := mem_Ico.mp hz
  obtain ⟨h,hw⟩ := C.along_ring hl b hz
  refine ⟨?_,hw⟩
  rcases h with h | h <;> rw [h.1] <;> exact C.depth_side hl b (by omega)

omit [DecidableEq V] in
theorem constant_side {l : ℕ} (hl : l ≤ m) (R : V → Prop)
    (hr : ∀ i ∈ C.ringE l, R (G.u i) ↔ R (G.v i)) (b : Side) {z : ℤ}
    (hz : -(l:ℤ) ≤ z ∧ z ≤ l) :
    R (C.atSide l b z) ↔ R (C.atSide l b l) := by
  apply line_constant (fun w => R (C.atSide l b w)) hz
  intro t ht ht'
  have he := hr (C.atEdge l b t) (mem_fourSides.mpr ⟨b,t,mem_Ico.mpr ⟨ht,ht'⟩,rfl⟩)
  rcases (C.along_ring hl b ⟨ht,ht'⟩).1 with h|h
  · rw [h.1,h.2] at he; exact he
  · rw [h.1,h.2] at he; exact he.symm

theorem to_corner {l : ℕ} (hl : l ≤ m) {j : V} (hj : j ∈ C.ringV l) :
    G.Joins (C.ringE l) j (C.point l l) := by
  intro R hr
  obtain ⟨⟨b,d⟩,z,hz,rfl⟩ := mem_fourSides.mp hj
  refine (C.constant_side hl R hr (b,d) (mem_Icc.mp hz)).trans ?_
  cases b
  · exact C.constant_side hl R hr (true,true) (sidePos_le l d)
  · exact C.constant_side hl R hr (false,true) (sidePos_le l d)

theorem connected {l : ℕ} (hl : l ≤ m) {p q : V}
    (hp : p ∈ C.ringV l) (hq : q ∈ C.ringV l) : G.Joins (C.ringE l) p q :=
  fun R hr => (C.to_corner hl hp R hr).trans (C.to_corner hl hq R hr).symm

omit [DecidableEq V] in
theorem card_ringE (l : ℕ) : (C.ringE l).card ≤ 8 * l := by
  refine (fourSides_card _ _).trans ?_
  rw [Int.card_Ico]
  omega

omit [DecidableEq I] in
theorem card_ringV {l : ℕ} (hl : 1 ≤ l) : (C.ringV l).card ≤ 12 * l := by
  refine (fourSides_card _ _).trans ?_
  rw [Int.card_Icc]
  omega

def levels (m : ℕ) := Icc 1 m

omit [DecidableEq I] in
theorem disjointV : (↑(levels m) : Set ℕ).PairwiseDisjoint C.ringV := by
  intro i hi j hj hij
  refine disjoint_left.mpr ?_
  intro p hp hq
  exact hij (((C.in_ring (mem_Icc.mp hi).2 p).mp hp).symm.trans
    ((C.in_ring (mem_Icc.mp hj).2 p).mp hq))

omit [DecidableEq V] in
theorem disjointE : (↑(levels m) : Set ℕ).PairwiseDisjoint C.ringE := by
  intro i hi j hj hij
  refine disjoint_left.mpr ?_
  intro e hp hq
  exact hij ((C.ring_edge_data (mem_Icc.mp hi).2 hp).1.symm.trans
    (C.ring_edge_data (mem_Icc.mp hj).2 hq).1)

end PeresOne.Network.Chart
end
end PartRing

section PartSpanning

noncomputable section
open Finset
namespace PeresOne.Network.Chart
variable {I V : Type*} {G : Network I V} {m : ℕ} {c₀ : ℝ} (C : G.Chart m c₀)

def Spans (S : Finset V) : Prop :=
  ∃ (γ : ℕ → V) (L : ℕ), γ 0 = C.point 0 0 ∧ m ≤ C.depth (γ L) ∧
    (∀ i ≤ L, γ i ∈ S) ∧ (∀ i < L, C.depth (γ (i+1)) ≤ C.depth (γ i) + 1)

variable {C} {S : Finset V} {k : V → ℝ}

theorem depth_zero (C : G.Chart m c₀) (j : V) :
    C.depth j = 0 ↔ j = C.point 0 0 := by
  constructor
  · intro h
    have he := C.recover j (h.le.trans (Nat.zero_le m))
    unfold depth radius at h
    rw [show C.X j = 0 by omega,show C.Y j = 0 by omega] at he
    exact he.symm
  · rintro rfl
    rw [C.depth_point (by simp [radius])]
    simp [radius]

theorem Spans.center (s : C.Spans S) : C.point 0 0 ∈ S := by
  obtain ⟨γ,L,h,_,hs,_⟩ := s
  rw [←h]
  exact hs 0 (Nat.zero_le _)

theorem Spans.hit (s : C.Spans S) {l : ℕ} (hl : l ≤ m) :
    ∃ j ∈ S, C.depth j = l := by
  obtain ⟨γ,L,h0,hL,hs,hstep⟩ := s
  have he : ∃ i, i ≤ L ∧ l ≤ C.depth (γ i) := ⟨L,le_rfl,hl.trans hL⟩
  let i := Nat.find he
  have hi : i ≤ L ∧ l ≤ C.depth (γ i) := Nat.find_spec he
  refine ⟨γ i,hs i hi.1,le_antisymm ?_ hi.2⟩
  by_cases hz : i = 0
  · rw [hz,(C.depth_zero _).mpr h0]; exact Nat.zero_le l
  have hprev : i - 1 < i := by omega
  have hlt : C.depth (γ (i-1)) < l := by
    apply lt_of_not_ge
    exact fun hh => Nat.find_min he hprev ⟨by omega,hh⟩
  have hnext := hstep (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hnext
  omega

variable [DecidableEq I] [DecidableEq V]

def Spans.contours (s : C.Spans S) (hk : ∀ j, k j ≠ 0 → C.depth j ≤ m) :
    G.Contours S k c₀ where
  levels := levels m
  vertices := C.ringV
  edges := C.ringE
  vdisj := C.disjointV
  edisj := C.disjointE
  cover := by
    intro j hj h
    have hp : 1 ≤ C.depth j :=
      Nat.one_le_iff_ne_zero.mpr (fun he => hj ((C.depth_zero _).mp he ▸ s.center))
    exact mem_biUnion.mpr ⟨C.depth j,mem_Icc.mpr ⟨hp,hk j h⟩,(C.in_ring (hk j h) j).mpr rfl⟩
  pin := by
    intro l hl p hp
    have hm := (mem_Icc.mp hl).2
    obtain ⟨q,hq,he⟩ := s.hit hm
    exact ⟨q,hq,C.connected hm hp ((C.in_ring hm q).mpr he)⟩
  lower := fun _ hl _ hi => (C.ring_edge_data (mem_Icc.mp hl).2 hi).2

theorem Spans.short (s : C.Spans S) (hk : ∀ j, k j ≠ 0 → C.depth j ≤ m) :
    (s.contours hk).Short 96 := by
  intro l hl
  have h1 : 1 ≤ l := (mem_Icc.mp hl).1
  change ((C.ringE l).card : ℝ) * (C.ringV l).card ≤ _
  have h2 : ((C.ringE l).card : ℝ) ≤ 8 * l := by exact_mod_cast C.card_ringE l
  have h3 : ((C.ringV l).card : ℝ) ≤ 12 * l := by exact_mod_cast C.card_ringV h1
  exact (mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end PeresOne.Network.Chart
end
end PartSpanning

section PartGridTest

noncomputable section
open Finset
namespace PeresOne.Network.Chart
variable {I V : Type*} [Fintype V] {G : Network I V} {m : ℕ}
    (C : G.Chart m (1/5)) (k : V → ℝ)

structure Smoothing (n : ℕ) (B : ℝ) where
  R : ℕ → ℝ
  pos : ∀ i, 0 < R i
  half : ∀ i, R (i+1) = R i / 2
  fits : ∀ i < n, 2 * R i ≤ m
  w : ℕ → V → ℝ
  height : ∀ i < n, ∀ j, w i j ≤ B / R i ^ 2
  mass : ∀ i < n, ∑ j, w i j ≤ 2
  range_bound : ∀ i < n, ∀ j, w i j ≠ 0 → (C.depth j : ℝ) ≤ 2 * R i
  average : ∀ j, (n : ℝ) * k j = ∑ i ∈ range n, w i j

variable {C k} {B : ℝ} {n : ℕ} {S : Finset V} (W : C.Smoothing k n B)

include W in
theorem Smoothing.enclosed (hn : 0 < n) (j : V) (h : k j ≠ 0) : C.depth j ≤ m := by
  by_contra! hh
  have hz : (n : ℝ) * k j = 0 := by
    rw [W.average]
    apply sum_eq_zero
    intro i hi
    have ht := mem_range.mp hi
    by_contra hv
    exact (not_le_of_gt (show (m:ℝ) < C.depth j by exact_mod_cast hh))
      ((W.range_bound i ht j hv).trans (W.fits i ht))
  exact (mul_ne_zero (by positivity : (n:ℝ) ≠ 0) h) hz

variable [DecidableEq I] [DecidableEq V]

def Smoothing.dyadic (hB : 0 ≤ B) (hn : 0 < n) (s : C.Spans S) :
    Dyadic (s.contours (W.enclosed hn)) n (4 * B) 2 where
  w := W.w
  envelope := fun i => B / W.R i ^ 2
  nonneg := fun i => div_nonneg hB (sq_nonneg _)
  grow := by
    intro i
    rw [W.half]
    have h := W.pos i
    field_simp
    linarith only [hB]
  bound := W.height
  mass := W.mass
  average := W.average
  support := by
    intro l hl j hj i hi h
    have he := (C.in_ring (mem_Icc.mp hl).2 j).mp hj
    have hle := W.range_bound i hi j h
    rw [he] at hle
    have hr := W.pos i
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg l : 0 ≤ (l:ℝ)) hle 2
    exact (mul_le_mul_of_nonneg_right hs hB).trans_eq (by ring)

variable [Fintype I]

include W in
theorem Smoothing.pinned {θ : ℝ} (hs : G.Safe θ) (hk : ∀ j, 0 ≤ k j)
    (hn : 0 < n) (hB : 0 ≤ B) (s : C.Spans S) :
    G.PinnedBound S k (7680 * B / n) := by
  have hp := (W.dyadic hB hn s).pinned hs (by norm_num) hn hk (by norm_num)
    (by positivity) (s.short _)
  convert hp using 1
  ring

end PeresOne.Network.Chart
end
end PartGridTest
end ArchiveSquare
