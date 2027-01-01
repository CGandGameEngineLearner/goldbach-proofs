import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.Cofinal

/-! # 共尾系统重新取商时的比较

新的规范等价类只包含保留的代表。用共同代表构造两种商的唯一比较图，再向两边搬运
良基性。两种构造均在对象模型中进行。
-/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对同一系统的两个实际极限，共同代表唯一确定商之间的关系同构。 -/
theorem di_compare_limits_l {A p T R q C S r D V : M.Domain}
    (left : Di_limit_d A p T R q C S) (right : Di_limit_d A p T R r D V) :
    ∃ g, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C D ∧
      (∀ x c d, Rd_entry_d x c q → Rd_entry_d x d r → Rd_entry_d c d g) ∧
      (∀ a b c d, Rd_entry_d a c g → Rd_entry_d b d g →
        (Rd_entry_d a b S ↔ Rd_entry_d c d V)) ∧
      ∀ g', Fn0_d C D g' →
        (∀ x c d, Rd_entry_d x c q → Rd_entry_d x d r → Rd_entry_d c d g') → g' = g := by
  have compatible (x y c d e : M.Domain) (xc : Rd_entry_d x c q) (yc : Rd_entry_d y c q)
      (xd : Rd_entry_d x d r) (ye : Rd_entry_d y e r) :
      d = e :=
    (right.kernel x y d e xd ye).mpr ((left.kernel x y c c xc yc).mp rfl)
  obtain ⟨g, graph, law, unique⟩ := qt_descend_l Z left.projection
    (fun c hc => (left.range c).mp hc) right.projection compatible
  have fn := fn0_function_l (ZF.modelsKP Z) graph
  have through {x c d : M.Domain} (xc : Rd_entry_d x c q) (cd : Rd_entry_d c d g) :
      Rd_entry_d x d r := by
    obtain ⟨e, _, xe⟩ := right.projection.2.1 x (left.projection.bound_l xc).1
    exact fn.1.2 c e d (law x c e xc xe) cd ▸ xe
  refine ⟨g, ⟨⟨fn, ?_⟩, ?_⟩, law, ?_, unique⟩
  · intro a b d ad bd
    obtain ⟨x, xa⟩ := (left.range a).mp (graph.bound_l ad).1
    obtain ⟨y, yb⟩ := (left.range b).mp (graph.bound_l bd).1
    exact (left.kernel x y a b xa yb).mpr ((right.kernel x y d d (through xa ad) (through yb bd)).mp rfl)
  · intro d hd
    obtain ⟨x, xd⟩ := (right.range d).mp hd
    obtain ⟨c, hc, xc⟩ := left.projection.2.1 x (right.projection.bound_l xd).1
    exact ⟨c, hc, law x c d xc xd⟩
  · intro a b c d ac bd
    obtain ⟨x, xa⟩ := (left.range a).mp (graph.bound_l ac).1
    obtain ⟨y, yb⟩ := (left.range b).mp (graph.bound_l bd).1
    exact (left.relation x y a b xa yb).trans (right.relation x y c d (through xa ac) (through yb bd)).symm

/-- 在共尾子系统上重新计算规范商。原商与新商的比较图逐边保持并反射关系。 -/
theorem di_cofinal_recompute_l {J L A p T R H q C S : M.Domain}
    (system : Di_system_d J L A p T R) (limit : Di_limit_d A p T R q C S)
    (inside : M.MemberSubset H J)
    (cofinal : ∀ i, M.mem i J → ∃ j, M.mem j H ∧ Rd_entry_d i j L) :
    ∃ L₀ A₀ p₀ T₀ R₀ q₀ C₀ S₀ e, Di_system_d H L₀ A₀ p₀ T₀ R₀ ∧
      Di_limit_d A₀ p₀ T₀ R₀ q₀ C₀ S₀ ∧ Di_classes_d A₀ T₀ q₀ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C C₀ ∧
      (∀ x c d, Rd_entry_d x c q → Rd_entry_d x d q₀ → Rd_entry_d c d e) ∧
      (∀ a b c d, Rd_entry_d a c e → Rd_entry_d b d e →
        (Rd_entry_d a b S ↔ Rd_entry_d c d S₀)) ∧
      (Wf_rel_d C S ↔ Wf_rel_d C₀ S₀) := by
  obtain ⟨L₀, A₀, p₀, T₀, R₀, r, restricted, tail, _, read⟩ :=
    di_cofinal_limit_l Z system limit inside cofinal
  obtain ⟨q₀, C₀, S₀, canonical, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) restricted
  obtain ⟨e, bij, commute, atom, _⟩ := di_compare_limits_l Z tail canonical
  obtain ⟨f, inverse, _, reverseAtom, _⟩ := di_compare_limits_l Z canonical tail
  refine ⟨L₀, A₀, p₀, T₀, R₀, q₀, C₀, S₀, e, restricted, canonical, classes, bij, ?_, atom, ?_⟩
  · intro x c d xc xd
    exact commute x c d ((read x c).mpr ⟨(canonical.projection.bound_l xd).1, xc⟩) xd
  · constructor
    · intro wellfounded
      exact wf_of_map_l Z wellfounded (fn0_of_function_l (ZF.modelsKP Z) inverse.1.1)
        (fun a b c d ab ac bd => (reverseAtom a b c d ac bd).mp ab)
    · intro wellfounded
      exact wf_of_map_l Z wellfounded (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)
        (fun a b c d ab ac bd => (atom a b c d ac bd).mp ab)

end YesMetaZFC.SetTheory.Internal
