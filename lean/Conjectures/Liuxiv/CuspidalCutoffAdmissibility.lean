import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
namespace Liuxiv.CuspidalCutoffAdmissibility

variable {k X H G : Type} [Field k] [AddCommGroup H] [DecidableEq H]

def cut (h : X → H) (d : H) (f : X → k) (x : X) := if h x = d then f x else 0

def tests (h : X → H) (U : Submodule k (X → k)) :=
  Submodule.span k {w | ∃ d, ∃ f ∈ U, w = cut h d f}

def ann (B : (X → k) →ₗ[k] (X → k) →ₗ[k] k) (S : Submodule k (X → k)) :=
  ⨅ w : S, LinearMap.ker (B w.val)

theorem equivariance (h : X → H) (U C E : Submodule k (X → k))
    (B : (X → k) →ₗ[k] (X → k) →ₗ[k] k) (P : Module.End k (X → k))
    (T : G → Module.End k (X → k)) (s : G → X ≃ X) (a : G → k)
    (formula : ∀ g f x, T g f x = a g * f (s g x))
    (drift : ∀ g, Set.Finite (Set.range (fun x => h (s g x) - h x)))
    (pieces : ∀ g d, ∀ f ∈ U, cut (fun x => h (s g x) - h x) d (T g f) ∈ U)
    (adj : ∀ g, ∃ l c, ∀ w ∈ tests h U, ∀ f ∈ E, B w (T g f) = c * B (T l w) f)
    (ce : C ≤ E) (st : ∀ g, ∀ f ∈ E, T g f ∈ E)
    (cusp : ∀ g, ∀ f ∈ C, T g f ∈ C)
    (sep : Disjoint C (ann B (tests h U)))
    (decomp : ∀ f ∈ E, P f ∈ C ∧ f - P f ∈ ann B (tests h U)) :
    (∀ g, ∀ w ∈ tests h U, T g w ∈ tests h U) ∧
    (∀ g, ∀ f ∈ E, P (T g f) = T g (P f)) ∧
    ∀ f ∈ E, f ∈ ann B (tests h U) ↔ P f = 0 := by
  classical
  have stable : ∀ g, ∀ w ∈ tests h U, T g w ∈ tests h U := by
    intro g
    change tests h U ≤ (tests h U).comap (T g)
    apply Submodule.span_le.mpr
    rintro _ ⟨d, f, hf, rfl⟩
    change T g (cut h d f) ∈ tests h U
    let δ : X → H := fun x => h (s g x) - h x
    let ds := (drift g).toFinset
    have split : T g (cut h d f) =
        ∑ b ∈ ds, cut h (d-b) (cut δ b (T g f)) := by
      funext x
      have hx : δ x ∈ ds := (drift g).mem_toFinset.mpr ⟨x,rfl⟩
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (δ x) hx]
      · have he : h x = d - δ x ↔ h (s g x) = d := by
          rw [eq_sub_iff_add_eq, add_comm, show δ x = h (s g x) - h x from rfl, sub_add_cancel]
        rw [formula]
        simp only [cut, he, formula]
        by_cases hd : h (s g x) = d <;> simp [hd]
      · intro b _ hb
        simp [cut, Ne.symm hb]
    rw [split]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨d-b,cut δ b (T g f),pieces g b f hf,rfl⟩
  have astable (g : G) (u : X → k) (hu : u ∈ E) (ha : u ∈ ann B (tests h U)) :
      T g u ∈ ann B (tests h U) := by
    obtain ⟨l,c,hc⟩ := adj g
    apply (Submodule.mem_iInf _).mpr
    intro w
    apply LinearMap.mem_ker.mpr
    have hz : B (T l w.val) u = 0 := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ha ⟨T l w.val,stable l w.val w.property⟩)
    rw [hc w.val w.property u hu,hz,mul_zero]
  refine ⟨stable,?_,?_⟩
  · intro g f hf
    obtain ⟨hp,hr⟩ := decomp f hf
    obtain ⟨hp',hr'⟩ := decomp _ (st g f hf)
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp sep _ (C.sub_mem hp' (cusp g _ hp))
    have hu := (ann B (tests h U)).sub_mem (astable g _ (E.sub_mem hf (ce hp)) hr) hr'
    rw [map_sub,sub_sub_sub_cancel_left] at hu
    exact hu
  · intro f hf
    obtain ⟨hp,hr⟩ := decomp f hf
    constructor
    · intro ha
      apply Submodule.disjoint_def.mp sep _ hp
      have hh := (ann B (tests h U)).sub_mem ha hr
      rwa [sub_sub_cancel] at hh
    · intro hz
      rwa [hz, sub_zero] at hr

theorem admissible [Group G] {V I : Type} [AddCommGroup V] [Module k V] [Fintype I]
    (R : Representation k G V) (v : V) (J : Subgroup G)
    (Y A : I → Type) (F : ∀ i, V →ₗ[k] (Y i → k))
    (S : ∀ i, Representation k G (Y i → k))
    (C : ∀ i, Submodule k (Y i → k)) (L : ∀ i, A i → Module.End k (Y i → k))
    (n : I → ℕ) (χ : ∀ i, Fin (n i) → A i → k) (points : ∀ i, Finset (Y i))
    (joint : ∀ x, (∀ i, F i x = 0) → x = 0)
    (cov : ∀ i g x, F i (R g x) = S i g (F i x))
    (cusp : ∀ i x, F i x ∈ C i)
    (comm : ∀ i a g, Commute (L i a) (S i g)) :
    let eqs := fun i (f : Y i → k) => ∀ t : Fin (n i) → A i,
      ((List.ofFn (fun j => L i (t j) - χ i j (t j) • (1 : Module.End k (Y i → k)))).prod) f = 0
    (∀ i, eqs i (F i v)) →
    (∀ i, ∀ f ∈ C i, eqs i f → (∀ g ∈ J, S i g f = f) →
      (∀ y ∈ points i, f y = 0) → f = 0) →
    let W := Submodule.span k (Set.range (fun g => R g v)) ⊓
      (⨅ g : J, LinearMap.ker (R g.val - 1))
    (∀ x ∈ Submodule.span k (Set.range (fun g => R g v)), ∀ i, eqs i (F i x)) ∧
    Function.Injective (fun x : W => fun i => fun y : points i => F i x.val y.val) ∧
    FiniteDimensional k W ∧ Module.finrank k W ≤ ∑ i, (points i).card := by
  classical
  intro eqs hev detect W
  have commuteList (i : I) (g : G) (l : List (Module.End k (Y i → k)))
      (hl : ∀ u ∈ l, Commute u (S i g)) : Commute l.prod (S i g) := by
    induction l with
    | nil => exact Commute.one_left _
    | cons u l ih =>
      rw [List.prod_cons]
      exact (hl u List.mem_cons_self).mul_left
        (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  have allEq : ∀ x ∈ Submodule.span k (Set.range (fun g => R g v)),
      ∀ i, eqs i (F i x) := by
    intro x hx i t
    let l := List.ofFn (fun j => L i (t j) - χ i j (t j) • (1 : Module.End k (Y i → k)))
    change l.prod (F i x) = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      have hc : Commute l.prod (S i g) := by
        apply commuteList
        intro u hu
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
        apply (comm i (t j) g).sub_left
        show (χ i j (t j) • (1 : Module.End k (Y i → k))) * S i g =
          S i g * (χ i j (t j) • (1 : Module.End k (Y i → k)))
        rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      rw [cov]
      change (l.prod * S i g) (F i v) = 0
      rw [hc.eq]
      change S i g (l.prod (F i v)) = 0
      have hv : l.prod (F i v) = 0 := hev i t
      rw [hv,map_zero]
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | smul c x _ hx => rw [map_smul,map_smul,hx,smul_zero]
  let ev : W →ₗ[k] ((i : I) → ↥(points i) → k) :=
    { toFun := fun x i y => F i x.val y.val
      map_add' := by
        intro x y
        funext i j
        change F i (x.val + y.val) j.val = F i x.val j.val + F i y.val j.val
        rw [map_add,Pi.add_apply]
      map_smul' := by
        intro c x
        funext i j
        change F i (c • x.val) j.val = c • F i x.val j.val
        rw [map_smul,Pi.smul_apply] }
  have trivialKer (x : W) (hx : ev x = 0) : x = 0 := by
    apply Subtype.ext
    apply joint x.val
    intro i
    apply detect i _ (cusp i _) (allEq x.val x.property.1 i)
    · intro g hg
      have hg' : (R g - 1) x.val = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp x.property.2 ⟨g,hg⟩)
      have fixed : R g x.val = x.val := sub_eq_zero.mp hg'
      rw [← cov, fixed]
    · intro y hy
      exact congrFun (congrFun hx i) ⟨y,hy⟩
  have inj : Function.Injective ev := by
    intro x y he
    exact sub_eq_zero.mp (trivialKer (x-y) (by rw [map_sub,he,sub_self]))
  refine ⟨allEq,inj,FiniteDimensional.of_injective ev inj,?_⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := ev) inj
  rw [Module.finrank_pi_fintype] at hdim
  simpa only [Module.finrank_pi,Fintype.card_coe] using hdim

end Liuxiv.CuspidalCutoffAdmissibility
