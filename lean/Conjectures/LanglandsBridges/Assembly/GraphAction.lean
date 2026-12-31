import Conjectures.LanglandsBridges.Assembly.SphericalPeriods
namespace V1Assembly
open LiuAssembly LiuSynthesis
noncomputable section
set_option maxHeartbeats 4200000
variable {G : Type} [Group G] (H J : Subgroup G)
abbrev Cosets := DoubleCoset.Quotient (H : Set G) (J : Set G)
abbrev Ops := Module.End ℂ (Cosets H J → ℂ)

def push (z : G) : Ops H J where
  toFun F y := F (DoubleCoset.mk H J (z*y.out))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def conv {n : ℕ} (g : Fin n → G) : Ops H J where
  toFun F y := ∑ i, F (DoubleCoset.mk H J (y.out*g i))
  map_add' := by intros F D; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intros c F; ext; simp [Finset.mul_sum]

theorem push_eq (z : G) (hz : z ∈ Subgroup.normalizer (H : Set G))
    (F : Cosets H J → ℂ) (x : G) :
    push H J z F (DoubleCoset.mk H J x) = F (DoubleCoset.mk H J (z*x)) := by
  obtain ⟨h,hh,k,hk,e⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk H J x)).symm
  apply congrArg F
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨z*h*z⁻¹,(hz h).mp hh,k,hk,?_⟩
  rw [e]
  group

theorem conv_eq {n : ℕ} (g : Fin n → G)
    (hp : ∀ k ∈ J, ∃ e : Equiv.Perm (Fin n), ∀ i, (g (e i))⁻¹*k*g i ∈ J)
    (F : Cosets H J → ℂ) (x : G) :
    conv H J g F (DoubleCoset.mk H J x) = ∑ i, F (DoubleCoset.mk H J (x*g i)) := by
  obtain ⟨h,hh,k,hk,e⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk H J x)).symm
  obtain ⟨p,hp'⟩ := hp k hk
  refine Eq.trans ?_ (Equiv.sum_comp p (fun i => F (DoubleCoset.mk H J (x*g i))))
  change (∑ i, F (DoubleCoset.mk H J ((DoubleCoset.mk H J x).out * g i))) = _
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg F
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨h,hh,_,hp' i,?_⟩
  rw [e]
  group

variable {T S Z : Type} [CommRing T] [Algebra ℂ T] [Group Z]

def graph (P : S → T) (L : Z →* T) {n : S → ℕ} (g : ∀ j, Fin (n j) → G)
    (z : Z →* G) : Subalgebra ℂ (T × Ops H J) :=
  Algebra.adjoin ℂ (Set.range (fun j => (P j, conv H J (g j))) ∪
    Set.range (fun a => (L a, push H J (z a))))

theorem graphAction (P : S → T) (L : Z →* T) {n : S → ℕ} (g : ∀ j, Fin (n j) → G)
    (z : Z →* G) (hz : ∀ a, z a ∈ Subgroup.normalizer (H : Set G))
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n j)), ∀ i, (g j (e i))⁻¹*k*g j i ∈ J)
    (rel : ∀ U : Ops H J, ((0 : T),U) ∈ graph H J P L g z → U = 0) :
    ∃ (B : Subalgebra ℂ T) (h : ∀ j, P j ∈ B) (ρ : B →ₐ[ℂ] Ops H J) (l : Z →* B),
      (∀ a, (l a).val = L a) ∧
      (∀ a F x, ρ (l a) F (DoubleCoset.mk H J x) = F (DoubleCoset.mk H J (z a*x))) ∧
      (∀ j F x, ρ ⟨P j,h j⟩ F (DoubleCoset.mk H J x) =
        ∑ i, F (DoubleCoset.mk H J (x*g j i))) := by
  let D := graph H J P L g z
  let p := (AlgHom.fst ℂ T (Ops H J)).comp D.val
  let q := (AlgHom.snd ℂ T (Ops H J)).comp D.val
  have inj : Function.Injective p := by
    intro x y h
    have a : x.val.1 - y.val.1 = 0 := sub_eq_zero.mpr h
    have b : (x.val.1-y.val.1,x.val.2-y.val.2) ∈ D := D.sub_mem x.property y.property
    rw [a] at b
    exact Subtype.ext (Prod.ext h (sub_eq_zero.mp (rel _ b)))
  let e := AlgEquiv.ofInjective p inj
  let ρ := q.comp e.symm.toAlgHom
  have law (t : T) (u : Ops H J) (hu : (t,u) ∈ D) (ht : t ∈ p.range) :
      ρ ⟨t,ht⟩ = u := by
    let a : D := ⟨(t,u),hu⟩
    have eq : (⟨t,ht⟩ : p.range) = e a := rfl
    change q (e.symm _) = _
    rw [eq,e.symm_apply_apply]
    rfl
  have v (j) : (P j,conv H J (g j)) ∈ D :=
    Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)
  have w (a) : (L a,push H J (z a)) ∈ D :=
    Algebra.subset_adjoin (Or.inr ⟨a,rfl⟩)
  have h (j) : P j ∈ p.range := ⟨⟨_,v j⟩,rfl⟩
  have k (a) : L a ∈ p.range := ⟨⟨_,w a⟩,rfl⟩
  refine ⟨p.range,h,ρ,L.codRestrict p.range k,fun _ => rfl,?_,?_⟩
  · intro a F x
    change ρ ⟨L a,k a⟩ F _ = _
    rw [law _ _ (w a)]
    exact push_eq H J _ (hz a) F x
  · intro j F x
    rw [law _ _ (v j)]
    exact conv_eq H J _ (hp j) F x
#print axioms graphAction
end
end V1Assembly
