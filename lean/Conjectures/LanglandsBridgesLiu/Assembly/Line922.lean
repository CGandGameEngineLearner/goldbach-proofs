import Conjectures.LanglandsBridgesLiu.Assembly.Chart921
namespace LiuGlobalTransfer
open scoped Topology
theorem characterLine {A : Type} [Group A] [TopologicalSpace A]
    (f : A → ℂ) (mul : ∀ x y, f (x*y) = f x * f y) (one : f 1 = 1)
    (lc : IsLocallyConstant f) :
    let tr := fun (a : A) (g : A → ℂ) (x : A) => g (x*a)
    let span := fun g => Submodule.span ℂ (Set.range fun a => tr a g)
    f ∉ (⊥ : Submodule ℂ (A → ℂ)) ∧
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ (⊥ : Submodule ℂ (A → ℂ)) → span g ⊔ ⊥ = span f)) ∧
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈L, tr j g=g) → g∈Y) := by
  classical
  intro tr span
  have ne : f ≠ 0 := fun hf => by simp [hf] at one
  have sm (a) : tr a f = f a • f := by
    ext x
    exact (mul x a).trans (mul_comm _ _)
  have self (g : A → ℂ) : g ∈ span g := by
    apply Submodule.subset_span
    exact ⟨1,by ext x; simp [tr]⟩
  have bound (z : ℂ) : span (z • f) ≤ Submodule.span ℂ {f} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change z • tr a f ∈ _
    rw [sm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f)))
  have eq : span f = Submodule.span ℂ {f} :=
    le_antisymm (by simpa using bound 1) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (self f)))
  refine ⟨by simpa using ne,?_,fun _ _ => ⟨Submodule.span ℂ {f},inferInstance,fun g hg _ => eq ▸ hg⟩⟩
  intro g hg
  rw [eq] at hg
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hg
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc x] with y ef
    change z • tr y f = z • tr x f
    rw [sm,sm,ef]
  · intro hn
    have nz : z ≠ 0 := by intro hz; apply hn; simp [hz]
    rw [sup_bot_eq,eq]
    refine le_antisymm (bound z) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    simpa [smul_smul,nz] using (span (z • f)).smul_mem z⁻¹ (self (z • f))
#print axioms characterLine

namespace Form
theorem abelianLift {A : Type} [Group A] [TopologicalSpace A]
    {rat : A → Prop} {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}
    (h : Automorphic rat f N) (comm : ∀ a b : A, a*b=b*a) :
    let tr := fun (a : A) (g : A → ℂ) (x : A) => g (x*a)
    let span := fun g => Submodule.span ℂ (Set.range fun a => tr a g)
    ∃ φ : A → ℂ, Automorphic rat φ ⊥ ∧
      (∀ (B : Type) (u : B → A) (K : B → Prop), (∃ v∈span f,v∉N ∧ ∀ a, K a → tr (u a) v - v ∈ N) ↔
        (∃ v∈span φ,v∉(⊥ : Submodule ℂ (A → ℂ)) ∧ ∀ a, K a → tr (u a) v - v ∈ (⊥ : Submodule ℂ (A → ℂ)))) ∧
      ∀ (B : Type) (R : Finset B) (u : B → A) (c : ℂ) (v : A → ℂ), v ∈ span f → v ∉ N →
        (∑ b∈R, tr (u b) v) - c • v ∈ N →
        ∀ g∈span φ, (∑ b∈R, tr (u b) g) - c • g ∈ (⊥ : Submodule ℂ (A → ℂ)) := by
  classical
  intro tr span
  obtain ⟨ξ,lc,rt,sc,_⟩ := h.centralCharacter
  let i : A →* Subgroup.center A := {
    toFun := fun a => ⟨a,Subgroup.mem_center_iff.mpr (fun b => comm b a)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let φ : A → ℂ := fun a => (ξ (i a)).val
  have mul (a b : A) : φ (a*b) = φ a * φ b := by simp [φ]
  have one : φ 1 = 1 := by simp [φ]
  have ci : Continuous i := continuous_id.subtype_mk _
  have localφ : IsLocallyConstant φ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    filter_upwards [ci.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).mp lc (i a))] with b hb
    exact congrArg Units.val hb
  obtain ⟨nz,sm,adm⟩ := characterLine φ mul one localφ
  have self (g : A → ℂ) : g ∈ span g := Submodule.subset_span ⟨1,by ext x; simp [tr]⟩
  have eig (a : A) (v) (hv : v ∈ span f) : N.mkQ (tr a v) = φ a • N.mkQ v := by
    let y : h.Space := ⟨N.mkQ v,v,hv,rfl⟩
    exact congrArg Subtype.val (sc (i a) y)
  have psi (a : A) (g) (hg : g ∈ span φ) : tr a g = φ a • g := by
    have bound : span φ ≤ Submodule.span ℂ {φ} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ x,funext fun b => (mul b x).trans (mul_comm _ _) |>.symm⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (bound hg)
    funext x
    change c * φ (x*a) = φ a * (c * φ x)
    rw [mul]; ring
  refine ⟨φ,⟨bot_le,nz,?_,?_,sm,adm⟩,?_,?_⟩
  · intro g hg a
    rw [Submodule.mem_bot] at hg ⊢
    subst g
    rfl
  · intro a ha b
    rw [mul,show φ a = 1 from congrArg Units.val (rt (i a) ha),one_mul]
  · intro B u K
    constructor
    · rintro ⟨v,hv,nv,fix⟩
      refine ⟨φ,self φ,nz,fun a ha => ?_⟩
      have vv : N.mkQ v ≠ 0 := fun e => nv ((Submodule.Quotient.mk_eq_zero N).mp e)
      have e : N.mkQ (tr (u a) v - v) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (fix a ha)
      rw [map_sub,eig (u a) v hv,sub_eq_zero] at e
      have val : φ (u a) = 1 := smul_left_injective ℂ vv (e.trans (one_smul ℂ _).symm)
      rw [Submodule.mem_bot,psi (u a) φ (self φ),val,one_smul,sub_self]
    · rintro ⟨v,hv,nv,fix⟩
      refine ⟨f,self f,h.2.1,fun a ha => ?_⟩
      have e := fix a ha
      rw [Submodule.mem_bot,sub_eq_zero,psi (u a) v hv] at e
      rw [Submodule.mem_bot] at nv
      have val : φ (u a) = 1 := smul_left_injective ℂ nv (e.trans (one_smul ℂ _).symm)
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ _ = 0
      rw [map_sub,eig (u a) f (self f),val,one_smul,sub_self]
  · intro B R u c v hv nv he g hg
    have vv : N.mkQ v ≠ 0 := fun e => nv ((Submodule.Quotient.mk_eq_zero N).mp e)
    have e : N.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero N).mpr he
    rw [map_sub,map_sum,map_smul,sub_eq_zero] at e
    simp only [fun a => eig a v hv,← Finset.sum_smul] at e
    have eq := smul_left_injective ℂ vv e
    simp only [Submodule.mem_bot,fun a => psi a g hg,← Finset.sum_smul,eq,sub_self]

#print axioms abelianLift
end Form
end LiuGlobalTransfer
