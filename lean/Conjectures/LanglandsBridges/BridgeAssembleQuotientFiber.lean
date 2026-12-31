import Mathlib
open Finset
theorem sesameMaximal (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (Q : Ideal R) [Q.IsMaximal] :
    ∃ φ : R →ₐ[k] k, ∀ f ∈ Q, φ f = 0 := by
  letI := Ideal.Quotient.field Q
  haveI := finite_of_finite_type_of_isJacobsonRing k (R ⧸ Q)
  refine ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q),?_⟩
  intro f hf
  have hm : Ideal.Quotient.mk Q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  change IsAlgClosed.lift (Ideal.Quotient.mk Q f) = (0 : k)
  rw [hm,map_zero]

set_option maxHeartbeats 1600000 in

theorem sesameSep : (by
  classical
  exact
    ∀ (k G X : Type) [Field k] [Group G] [MulAction G X]
      (A : Subalgebra k (X → k)),
      let orb := fun x : X => Set.range (fun g : G => g • x)
      let cl := fun x : X => {y : X | ∀ f : A, (∀ g : G, f.val (g • x) = 0) → f.val y = 0}
      let inv := fun f : A => ∀ (g : G) (x : X), f.val (g • x) = f.val x
      (∀ φ : A →ₐ[k] k, ∃ x, ∀ f : A, φ f = f.val x) →
      IsAlgClosed k → Algebra.FiniteType k A →
      ∀ E : A →ₗ[k] A, E 1 = 1 → (∀ f, inv (E f)) →
      (∀ f, (E f).val ∈ Submodule.span k (Set.range fun g : G => (fun x => f.val (g • x)))) →
      ∀ x y, cl x = orb x → cl y = orb y →
        (∀ f : A, inv f → f.val x = f.val y) → ∃ g : G, g • x = y) := by
  classical
  intro k G X _ _ _ A orb cl inv ev ac ft E e1 ei es x y hx hy he
  let J : X → Ideal A := fun x => ⨅ g : G,
    RingHom.ker ((Pi.evalAlgHom k (fun _ : X => k) (g • x)).comp A.val)
  have jm (x : X) (f : A) : f ∈ J x ↔ ∀ g : G, f.val (g • x) = 0 :=
    Submodule.mem_iInf _
  have ez (x : X) (f : A) (hf : f ∈ J x) : (E f).val x = 0 := by
    have v := es f
    generalize (E f).val = z at v ⊢
    induction v using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,rfl⟩ := hu
      exact (jm x f).mp hf g
    | zero => rfl
    | add a b _ _ ha hb => simp [ha,hb]
    | smul a b _ hb => simp [hb]
  have nt : J x ⊔ J y ≠ ⊤ := by
    intro h
    obtain ⟨a,ha,b,hb,t⟩ := Submodule.mem_sup.mp
      (show (1:A) ∈ J x ⊔ J y by rw [h]; trivial)
    have u := ez x a ha
    rw [he (E a) (ei _)] at u
    have e := congrArg E t
    rw [map_add,e1] at e
    have z : (E a).val y + (E b).val y = (1:k) := congrArg (fun f : A => f.val y) e
    rw [u,ez y b hb,add_zero] at z
    exact zero_ne_one z
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_le_maximal _ nt
  obtain ⟨φ,hφ⟩ := sesameMaximal k A Q
  obtain ⟨z,hz⟩ := ev φ
  have mem (t : X) (ht : J t ≤ Q) : z ∈ cl t := by
    intro f hf
    rw [← hz]
    exact hφ _ (ht ((jm _ _).mpr hf))
  obtain ⟨g,hg⟩ := (show z ∈ orb x by rw [← hx]; exact mem x (le_sup_left.trans hq))
  obtain ⟨b,hb⟩ := (show z ∈ orb y by rw [← hy]; exact mem y (le_sup_right.trans hq))
  change g • x = z at hg
  change b • y = z at hb
  exact ⟨b⁻¹*g, by rw [mul_smul,hg,←hb,inv_smul_smul]⟩

set_option maxHeartbeats 1600000 in

theorem sesameSel : (by
  classical
  exact
    ∀ (k G X : Type) [Field k] [Group G] [MulAction G X]
      (A : Subalgebra k (X → k)),
      let orb := fun x : X => Set.range (fun g : G => g • x)
      let cl := fun x : X => {y : X | ∀ f : A, (∀ g : G, f.val (g • x) = 0) → f.val y = 0}
      let inv := fun f : A => ∀ (g : G) (x : X), f.val (g • x) = f.val x
      IsNoetherianRing A →
      (∀ f : A, ∀ g : G, (fun x => f.val (g • x)) ∈ A) →
      (∀ x, ∃ f : A, f.val x ≠ 0 ∧ ∀ y ∈ cl x, f.val y ≠ 0 → y ∈ orb x) →
      ∀ x, ∃ y ∈ cl x, cl y = orb y ∧ ∀ f : A, inv f → f.val y = f.val x) := by
  classical
  intro k G X _ _ _ A orb cl inv noeth action loc x
  let J : X → Ideal A := fun x => ⨅ g : G,
    RingHom.ker ((Pi.evalAlgHom k (fun _ : X => k) (g • x)).comp A.val)
  have jm (x : X) (f : A) : f ∈ J x ↔ ∀ g : G, f.val (g • x) = 0 :=
    Submodule.mem_iInf _
  have step (y z : X) (e : z ∈ cl y) : J y ≤ J z := by
    intro f hf
    rw [jm] at hf ⊢
    intro g
    exact e ⟨_,action f g⟩ (fun h => by
      change f.val (g • h • y) = 0
      rw [← mul_smul]
      exact hf _)
  have self (y) : y ∈ cl y := by
    intro f hf
    simpa using hf 1
  let T := J '' cl x
  have wf : WellFounded ((· > ·) : Ideal A → Ideal A → Prop) :=
    (IsNoetherian.wf (R := A) (M := A) inferInstance)
  obtain ⟨_,⟨y,hy,rfl⟩,hmax⟩ := wf.has_min T ⟨J x,x,self x,rfl⟩
  refine ⟨y,hy,?_,?_⟩
  · ext z
    constructor
    · intro hz
      have hzy := step y z hz
      have hzx : z ∈ cl x := fun f hf => hz f ((jm y f).mp (step _ _ hy ((jm x f).mpr hf)))
      have eq := le_of_eq (le_antisymm hzy (by exact (not_lt_iff_le_imp_ge.mp (show ¬J y < J z from hmax _ ⟨z,hzx,rfl⟩)) hzy)).symm
      obtain ⟨f,hf,locf⟩ := loc y
      have ex : ∃ g : G, f.val (g • z) ≠ 0 := by
        by_contra! hn
        exact hf (self y f ((jm y f).mp (eq ((jm z f).mpr hn))))
      obtain ⟨g,hg⟩ := ex
      obtain ⟨a,ha⟩ := locf (g • z) (fun q hq => (jm z q).mp (hzy ((jm y q).mpr hq)) g) hg
      change a • y = g • z at ha
      exact ⟨g⁻¹*a,by dsimp; rw [mul_smul,ha,inv_smul_smul]⟩
    · rintro ⟨g,rfl⟩ f hf
      exact hf g
  · intro f hf
    exact sub_eq_zero.mp (hy (f - algebraMap k A (f.val x)) (fun g => sub_eq_zero.mpr (hf _ _)))

set_option maxHeartbeats 1500000 in

theorem Conjectures.LanglandsBridges.BridgeAssembleQuotientFiber : (by
  classical
  exact
    ∀ (k G X : Type) [Field k] [Group G] [MulAction G X]
      (A : Subalgebra k (X → k)),
      let orb := fun x : X => Set.range (fun g : G => g • x)
      let cl := fun x : X => {y : X | ∀ f : A, (∀ g : G, f.val (g • x) = 0) → f.val y = 0}
      let inv := fun f : A => ∀ (g : G) (x : X), f.val (g • x) = f.val x
      IsAlgClosed k → Algebra.FiniteType k A →
      (∀ φ : A →ₐ[k] k, ∃ x, ∀ f : A, φ f = f.val x) →
      (∀ f : A, ∀ g : G, (fun x => f.val (g • x)) ∈ A) →
      (∀ x, ∃ f : A, f.val x ≠ 0 ∧ ∀ y ∈ cl x, f.val y ≠ 0 → y ∈ orb x) →
      ∀ E : A →ₗ[k] A, E 1 = 1 → (∀ f, inv (E f)) →
      (∀ f, (E f).val ∈ Submodule.span k (Set.range fun g : G => (fun x => f.val (g • x)))) →
      ∀ x, ∃ y ∈ cl x, cl y = orb y ∧ (∀ f : A, inv f → f.val y = f.val x) ∧
        ∀ z, cl z = orb z → (∀ f : A, inv f → f.val z = f.val x) → orb z = orb y) := by
  classical
  intro k G X _ _ _ A orb cl inv ac ft ev act loc E e1 ei es x
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨y,hy,cy,ey⟩ := sesameSel k G X A inferInstance act loc x
  refine ⟨y,hy,cy,ey,?_⟩
  intro z cz ez
  obtain ⟨g,hg⟩ := sesameSep k G X A ev ac ft E e1 ei es z y cz cy
    (fun f hf => (ez f hf).trans (ey f hf).symm)
  ext t
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*g⁻¹,by dsimp; rw [←hg,mul_smul,inv_smul_smul]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a*g,by dsimp; rw [mul_smul,hg]⟩
