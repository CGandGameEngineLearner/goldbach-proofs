import Lib.ClassField.GaloisCohomology.FiniteCohomology
import New.Congruences.FirstOrder.RitterWeissTateCohomology

/-! # Recovering the norm condition of the global Ritter–Weiss term

For a finite p-group, vanishing of ordinary cohomology in degrees one
and two on all subgroups implies that every fixed vector is a norm.
This gives the Tate degree-zero condition of the comparison kernel
on a Sylow subgroup even when it has several generators. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open Function New.DiscreteModule
open scoped BigOperators
variable {D : Type} [Group D] [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
variable (M : New.DiscreteModule ℤ D)

private def cosetCoordinates (N : Subgroup D) [N.Normal] : ((D ⧸ N) × N) ≃ D := by
  classical
  let π := QuotientGroup.mk' N
  have hπ (q : D ⧸ N) : π q.out = q := Quotient.out_eq' q
  let t := fun a : (D ⧸ N) × N ↦ a.1.out * a.2.val
  have ht (q : D ⧸ N) (n : N) : π (t (q,n)) = q := by
    change π (q.out * n.val) = q
    rw [map_mul, hπ, show π n.val = 1 from (QuotientGroup.eq_one_iff n.val).mpr n.property, mul_one]
  apply Equiv.ofBijective t
  constructor
  · rintro ⟨q,a⟩ ⟨r,b⟩ h
    obtain rfl : q = r := (ht q a).symm.trans ((congrArg π h).trans (ht r b))
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro g
    have hmem : (π g).out⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp <| by
      change π ((π g).out⁻¹ * g) = 1
      rw [map_mul, map_inv, hπ, inv_mul_cancel]
    exact ⟨⟨π g, ⟨_, hmem⟩⟩, mul_inv_cancel_left _ _⟩

private theorem cyclic_norm {P W : Type} [Group P] [Fintype P] [TopologicalSpace P]
    [DiscreteTopology P] [IsCyclic P] [AddCommGroup W] [m : Module ℤ W]
    [TopologicalSpace W] [DiscreteTopology W] (ρ : Representation ℤ P W)
    (h : Subsingleton (New.H2 ρ)) (x : ρ.invariants) : ∃ a, ∑ g : P, ρ g a = x.val := by
  have hm : m = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  subst m
  obtain ⟨s,hs⟩ := IsCyclic.exists_generator (α := P)
  obtain ⟨a,ha⟩ := (cyclicClass_eq_zero_iff_mem_norm_of_isCyclic ρ hs x).mp (h.elim _ _)
  exact ⟨a,congrArg Subtype.val ha⟩

/-- A normal subgroup with cyclic quotient suffices for one norm-descent
step. Inflation in degree two uses the vanishing in degree one on the subgroup. -/
theorem norm_surjective_of_cyclic_quotient (N : OpenNormalSubgroup D)
    [Fintype N.toSubgroup] [Fintype (D ⧸ N.toSubgroup)] [IsCyclic (D ⧸ N.toSubgroup)]
    (h1 : letI := (M.restrictTo N.toSubgroup).moduleR; New.IsTrivialH1 (M.restrictTo N.toSubgroup).ρ) (h2 : Subsingleton M.H2)
    (hN : ∀ z : (M.restrictTo N.toSubgroup).H0, ∃ a, ∑ n : N.toSubgroup, M.ρ n.val a = z.val)
    (x : M.H0) : ∃ a, ∑ g : D, M.ρ g a = x.val := by
  classical
  let Q := D ⧸ N.toSubgroup
  let V := M.fixedModule N
  let _ : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
  let hfixed : Subsingleton V.H2 := ⟨fun a b ↦
    M.infH2_injective_of_isTrivialH1 N h1 (h2.elim _ _)⟩
  let y : V.H0 := ⟨⟨x.val, fun n ↦ x.property n.val⟩, fun q ↦ by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
    exact Subtype.ext (x.property g)⟩
  obtain ⟨z,hz⟩ := @cyclic_norm Q V.V _ _ _ _ _ _ V.moduleR _ _ V.ρ hfixed y
  obtain ⟨a,ha⟩ := hN z
  refine ⟨a, ?_⟩
  have hsum := congrArg (fun t : V.V ↦ (t.val : M.V)) hz
  have hsub : ∑ n : N.toSubgroup, M.ρ n.val a = z.val := ha
  have he (q : Q) : (V.ρ q z).val = M.ρ q.out z.val := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  change ∑ g : D, M.ρ g a = x.val
  calc
    _ = ∑ t : Q × N.toSubgroup, M.ρ (cosetCoordinates N.toSubgroup t) a :=
      ((cosetCoordinates N.toSubgroup).sum_comp (fun g ↦ M.ρ g a)).symm
    _ = ∑ q : Q, M.ρ q.out z.val := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      rw [← hsub, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by change M.ρ (q.out * n.val) a = _; rw [map_mul]; rfl
    _ = x.val := by
      change (∑ q : Q, V.ρ q z : V.V).val = x.val at hsum
      let j : V.V →+ M.V := ⟨⟨fun a ↦ a.val, rfl⟩, fun _ _ ↦ rfl⟩
      have hj : j (∑ q : Q, V.ρ q z) = x.val := hsum
      rw [map_sum] at hj
      exact (Finset.sum_congr rfl fun q _ ↦ (he q).symm).trans hj

/-- Tate degree zero vanishes on every subgroup of a finite p-group if
ordinary degrees one and two vanish on all its subgroups. -/
theorem subgroup_norm_surjective_of_h1_h2 {p : ℕ} [Fact p.Prime] (P : Subgroup D) [Fintype P]
    (hp : IsPGroup p P)
    (h1 : ∀ H : Subgroup D, H ≤ P → letI := (M.restrictTo H).moduleR; New.IsTrivialH1 (M.restrictTo H).ρ)
    (h2 : ∀ H : Subgroup D, H ≤ P → Subsingleton (M.restrictTo H).H2) (x : (M.restrictTo P).H0) :
    ∃ a, ∑ g : P, M.ρ g.val a = x.val := by
  classical
  let claim (n : ℕ) := ∀ (H : Subgroup D) [Fintype H], Nat.card H = n → H ≤ P →
    ∀ y : (M.restrictTo H).H0, ∃ a, ∑ h : H, M.ρ h.val a = y.val
  suffices ∀ n, claim n from this _ P rfl le_rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ hcard hle y
    by_cases small : n ≤ 1
    · have ho : 0 < Nat.card H := Nat.card_pos
      let _ := (Nat.card_eq_one_iff_unique.mp (show Nat.card H = 1 by omega)).1
      exact ⟨y.val, (Fintype.sum_subsingleton _ (1 : H)).trans (y.property 1)⟩
    · have hp' : Nat.Prime p := Fact.out
      obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hp.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle))
      have hkpos : 0 < k := by
        by_contra! h
        rw [show k = 0 by omega, pow_zero] at hk
        omega
      obtain ⟨N,hN⟩ := Sylow.exists_subgroup_card_pow_prime p (G := H) (n := k-1)
        (by rw [hk]; exact pow_dvd_pow p (by omega : k - 1 ≤ k))
      have hi : N.index = p := by
        have e := N.card_mul_index
        rw [hN, hk, show k = (k-1)+1 by omega, pow_succ] at e
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos (k-1)) e
      let hn : N.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hk, hp'.pow_minFac (by omega)])
      let O : OpenNormalSubgroup H := ⟨⟨N,isOpen_discrete _⟩, hn⟩
      let K := N.map H.subtype
      let e : K ≃* N := (Subgroup.equivMapOfInjective N H.subtype H.subtype_injective).symm
      have hKP : K ≤ P := fun _ ⟨n,_,hn⟩ ↦ hn ▸ hle n.property
      have he (j : K) : (e j).val.val = j.val := by
        change (e.symm (e j)).val = j.val
        rw [e.symm_apply_apply]
      have hlt : Nat.card K < n := by
        rw [Nat.card_congr e.toEquiv, hN, ← hcard, hk]
        exact Nat.pow_lt_pow_right hp'.one_lt (by omega)
      let _ : Fintype N := Fintype.ofFinite _
      let _ : Fintype K := Fintype.ofFinite _
      let _ : Fintype (H ⧸ N) := Fintype.ofFinite _
      let _ : IsCyclic (H ⧸ N) := isCyclic_of_prime_card (N.index_eq_card.symm.trans hi)
      apply norm_surjective_of_cyclic_quotient (M.restrictTo H) O ?_ (h2 H hle) ?_ y
      · intro f
        let _ := (M.restrictTo K).moduleR
        let z : New.Z1 (M.restrictTo K).ρ :=
          ⟨fun j ↦ f.val (e j), continuous_of_discreteTopology, fun a b ↦ by
            change f.val (e (a*b)) = f.val (e a) + M.ρ a.val (f.val (e b))
            rw [map_mul, f.property.2]
            rw [← he a]
            rfl⟩
        obtain ⟨m,hm⟩ := h1 K hKP z
        refine ⟨m, fun a ↦ ?_⟩
        have hval := hm (e.symm a)
        change f.val (e (e.symm a)) = M.ρ (e.symm a).val m - m at hval
        change f.val a = M.ρ a.val.val m - m
        have hbase : (e.symm a).val = a.val.val := by simpa only [e.apply_symm_apply] using (he (e.symm a)).symm
        simpa only [e.apply_symm_apply, hbase] using hval
      · intro z
        let z' : (M.restrictTo K).H0 := ⟨z.val, fun j ↦ by
          change M.ρ j.val z.val = z.val
          rw [← he j]
          exact z.property (e j)⟩
        obtain ⟨a,ha⟩ := ih (Nat.card K) hlt K rfl hKP z'
        exact ⟨a, ((e.symm.toEquiv).sum_comp (fun g : K ↦ M.ρ g.val a)).trans ha⟩

/-- The class-formation order and generation statements on subgroups of a
single Sylow group supply the global norm required by the upper comparison. -/
theorem h0TateVanishes_of_fundamental_restrictions {G A : Type}
    [Group G] [Fintype G] [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    {ρ : Representation ℤ G A} (z : New.Z2 ρ)
    {p : ℕ} [Fact p.Prime] (P : Subgroup G) [Fintype P] (hp : IsPGroup p P)
    (h1 : ∀ H ≤ P, ∀ a : H → A, (∀ g h : H, a (g*h) = a g + ρ g.val (a h)) →
      ∃ m : A, ∀ g : H, a g = ρ g.val m - m)
    (hord : ∀ H ≤ P, ∀ (k : ℤ) (a : H → A),
      (∀ g h : H, k • z.val (g.val,h.val) = ρ g.val (a h) - a (g*h) + a g) → (Nat.card H : ℤ) ∣ k)
    (hgen : ∀ H ≤ P, ∀ u : H × H → A,
      (∀ g h k : H, ρ g.val (u (h,k)) - u (g*h,k) + u (g,h*k) - u (g,h) = 0) →
      ∃ (k : ℤ) (a : H → A), ∀ g h : H,
        u (g,h) = k • z.val (g.val,h.val) + (ρ g.val (a h) - a (g*h) + a g)) :
    @H0TateVanishes P (action z).asModule _ _ _ (restrictSubgroupModule P (action z).asModule) := by
  classical
  let _ : TopologicalSpace (A × Delta G) := ⊥
  let _ : DiscreteTopology (A × Delta G) := ⟨rfl⟩
  let V : New.DiscreteModule ℤ G := .of (action z) continuous_of_discreteTopology
  apply h0TateVanishes_asModule_of_rep
  intro a ha
  apply subgroup_norm_surjective_of_h1_h2 V P hp ?_ ?_ ⟨a,ha⟩
  · intro H hH f
    exact h1_tateAction_eq_zero z H (h1 H hH) (hord H hH) f.val f.property.2
  · intro H hH
    apply subsingleton_of_forall_eq 0
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      have hc (g h k : H) :
          action z g.val (u.val (h,k)) - u.val (g*h,k) + u.val (g,h*k) - u.val (g,h) = 0 := by
        have he := u.property.2 g h k
        change u.val (g*h,k) = u.val (g,h*k) - u.val (g,h) + action z g.val (u.val (h,k)) at he
        rw [he]
        abel
      obtain ⟨c,hc⟩ := h2_tateAction_eq_zero z H (hgen H hH) u.val hc
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c,continuous_of_discreteTopology,hc⟩

end New.OddPart.RitterWeiss.Tate
