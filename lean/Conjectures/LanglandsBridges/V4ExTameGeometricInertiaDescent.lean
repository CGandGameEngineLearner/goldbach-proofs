import Mathlib
import Conjectures.LanglandsBridges.V3LevelTameFrobeniusTraceObstruction

namespace Ex4

theorem nil {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (B : Module.End k V)
    (ht : ∀ n : ℕ, LinearMap.trace k V (B ^ (n+1)) = 0) : IsNilpotent B := by
  let U := Submodule.span k (Set.range (fun n : ℕ => B ^ n))
  have mem (n : ℕ) : B ^ n ∈ U := Submodule.subset_span ⟨n, rfl⟩
  have aux (C : Module.End k V) (hC : C ∈ U) : B * C ∈ U ∧ Commute B C ∧
      ∀ m : ℕ, LinearMap.trace k V (B ^ (m+1) * C) = 0 := by
    unfold U at hC
    induction hC using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine ⟨by rw [← pow_succ']; exact mem _, Commute.self_pow _ _, ?_⟩
      intro m
      rw [← pow_add, Nat.add_right_comm m 1 n]
      exact ht _
    | zero => simp [Commute, SemiconjBy]
    | add x y _ _ hx hy =>
      refine ⟨by rw [mul_add]; exact U.add_mem hx.1 hy.1, hx.2.1.add_right hy.2.1, ?_⟩
      intro m
      rw [mul_add, map_add, hx.2.2 m, hy.2.2 m, add_zero]
    | smul c x _ hx =>
      refine ⟨by rw [mul_smul_comm]; exact U.smul_mem c hx.1, ?_, ?_⟩
      · show B * (c • x) = (c • x) * B
        rw [mul_smul_comm, smul_mul_assoc, hx.2.1.eq]
      · intro m
        rw [mul_smul_comm, map_smul, hx.2.2 m, smul_zero]
  -- Stabilize multiplication by B inside the span of its powers.
  let T : Module.End k U := (LinearMap.mulLeft k B).restrict (fun C hC => (aux C hC).1)
  have ap (m : ℕ) (x : U) : ((T ^ m) x).val = B ^ m * x.val := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change B * ((T ^ m) x).val = B ^ (m+1) * x.val
      rw [ih, pow_succ', mul_assoc]
  obtain ⟨n, he⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_iInf_range_pow_eq T)
  let i := n + 1
  have hi : n ≤ i := Nat.le_succ _
  have hr : LinearMap.range (T ^ i) = LinearMap.range (T ^ (i + i)) :=
    (he i hi).symm.trans (he (i + i) (hi.trans (Nat.le_add_right _ _)))
  let z : U := ⟨1, by simpa using mem 0⟩
  have hz : (T ^ i) z ∈ LinearMap.range (T ^ (i + i)) := by
    rw [← hr]
    exact LinearMap.mem_range_self _ _
  obtain ⟨d, hd⟩ := hz
  have hb : B ^ (i + i) * d.val = B ^ i := by
    have h : ((T ^ (i + i)) d).val = ((T ^ i) z).val := congrArg Subtype.val hd
    rw [ap, ap, show z.val = 1 from rfl, mul_one] at h
    exact h
  -- This polynomial in B is a projection fixing the image of B^i.
  let e := B ^ i * d.val
  have ha := aux d.val d.property
  have eq : e * B ^ i = B ^ i := by
    unfold e
    rw [mul_assoc, ← (ha.2.1.pow_left i).eq, ← mul_assoc, ← pow_add, hb]
  have eid : IsIdempotentElem e := by
    show e * (B ^ i * d.val) = e
    rw [← mul_assoc, eq]
  have ez : e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero eid (ha.2.2 n)
  rw [ez, zero_mul] at eq
  exact ⟨i, eq.symm⟩

theorem nilFromTraces {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A : Module.End k V)
    (h : ∀ m : ℕ, LinearMap.trace k V (A ^ m) = LinearMap.trace k V 1) :
    IsNilpotent (A - 1) := by
  apply nil
  have hv (n m : ℕ) : LinearMap.trace k V ((A-1)^(n+1) * A^m) = 0 := by
    induction n generalizing m with
    | zero => rw [zero_add, pow_one, sub_mul, one_mul, ← pow_succ', map_sub, h, h, sub_self]
    | succ n ih =>
      rw [pow_succ, mul_assoc, sub_mul, one_mul, ← pow_succ', mul_sub, map_sub,
        ih, ih, sub_zero]
  exact fun n => by simpa only [pow_zero, mul_one] using hv n 0

end Ex4

namespace Ex4

theorem kill (E V Γ : Type) [Field E] [CharZero E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Group Γ]
    (N : Subgroup Γ) (ρ : Representation E Γ V) (hc : ∀ i j : N, Commute i j)
    (hn : ∀ (g : Γ) (i : N), ∃ j : N, g * i.val * g⁻¹ = j.val)
    (hss : ∀ U : Submodule E V, (∀ g : Γ, ∀ x ∈ U, ρ g x ∈ U) →
      ∃ W : Submodule E V, (∀ g : Γ, ∀ x ∈ W, ρ g x ∈ W) ∧ IsCompl U W)
    (hu : ∀ i : N, IsNilpotent (ρ i.val - 1)) : ∀ i : N, ρ i.val = 1 := by
  classical
  let U : Submodule E V := ⨅ i : N, LinearMap.ker (ρ i.val - 1)
  have memU (x : V) : x ∈ U ↔ ∀ i : N, ρ i.val x = x := by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
  have hU : ∀ g : Γ, ∀ x ∈ U, ρ g x ∈ U := by
    intro g x hx
    apply (memU _).mpr
    intro i
    obtain ⟨j, hj⟩ := hn g⁻¹ i
    rw [inv_inv] at hj
    have he : i.val * g = g * j.val := by
      rw [← hj, mul_assoc g⁻¹, mul_inv_cancel_left]
    change (ρ i.val * ρ g) x = ρ g x
    rw [← map_mul, he, map_mul, Module.End.mul_apply]
    exact congrArg (ρ g) ((memU x).mp hx j)
  obtain ⟨W, hW, hw⟩ := hss U hU
  have hbot : W = ⊥ := by
    by_contra hne
    let T : Set (Submodule E V) :=
      {Y | Y ≤ W ∧ Y ≠ ⊥ ∧ ∀ j : N, ∀ y ∈ Y, ρ j.val y ∈ Y}
    have hT : T.Nonempty := ⟨W, le_rfl, hne, fun j => hW j.val⟩
    let dim := fun Y : Submodule E V => Module.finrank E Y
    let Y := Function.argminOn dim T hT
    have hy : Y ∈ T := Function.argminOn_mem dim T hT
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy.2.1
    have hvU : v ∈ U := by
      apply (memU v).mpr
      intro i
      let A : Module.End E V := ρ i.val - 1
      let P := Y ⊓ LinearMap.ker A
      have ham (x : V) (hx : x ∈ Y) : A x ∈ Y := by
        change ρ i.val x - x ∈ Y
        exact Y.sub_mem (hy.2.2 i x hx) hx
      have hpne : P ≠ ⊥ := by
        obtain ⟨n, hnil⟩ := hu i
        have hx : (A ^ n) v = 0 := by
          change A ^ n = 0 at hnil
          rw [hnil]
          rfl
        have aux (m : ℕ) : ∀ x ∈ Y, x ≠ (0 : V) → (A ^ m) x = 0 → P ≠ ⊥ := by
          induction m with
          | zero =>
            intro x _ hx h
            rw [pow_zero, Module.End.one_apply] at h
            exact (hx h).elim
          | succ m ih =>
            intro x hxy hx h
            by_cases he : A x = 0
            · exact (Submodule.ne_bot_iff P).mpr
                ⟨x, ⟨hxy, LinearMap.mem_ker.mpr he⟩, hx⟩
            rw [pow_succ, Module.End.mul_apply] at h
            exact ih (A x) (ham x hxy) he h
        exact aux n v hv hv0 hx
      have hpt : P ∈ T := by
        refine ⟨le_trans inf_le_left hy.1, hpne, ?_⟩
        intro j x hx
        have hax : ρ i.val x - x = 0 := LinearMap.mem_ker.mp hx.2
        have hcomm : i.val * j.val = j.val * i.val :=
          congrArg (fun k : N => k.val) (hc i j).eq
        refine ⟨hy.2.2 j x hx.1, LinearMap.mem_ker.mpr ?_⟩
        change (ρ i.val * ρ j.val) x - ρ j.val x = 0
        rw [← map_mul, hcomm, map_mul, Module.End.mul_apply, sub_eq_zero.mp hax, sub_self]
      have hpy : P = Y :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (Function.argminOn_le dim T hpt)
      have hvp : v ∈ P := by rw [hpy]; exact hv
      have hzero : ρ i.val v - v = 0 := LinearMap.mem_ker.mp hvp.2
      exact sub_eq_zero.mp hzero
    exact hv0 (Submodule.disjoint_def.mp hw.disjoint v hvU (hy.1 hv))
  have htop : U = ⊤ := by
    have h := hw.sup_eq_top
    rwa [hbot, sup_bot_eq] at h
  intro i
  apply LinearMap.ext
  intro x
  have hx : x ∈ U := by simp only [htop, Submodule.mem_top]
  exact (memU x).mp hx i

end Ex4

namespace Ex4

theorem dense (E V Γ : Type) [Field E] [TopologicalSpace E] [T2Space E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] (I : Subgroup Γ) (u : Γ)
    (ρ : Representation E Γ V)
    (hcent : ∀ (g : Γ) (i : I), Commute (ρ g) (ρ i.val))
    (hd : Dense {g : Γ | ∃ (i : I) (n : ℤ), g = i.val * u ^ n})
    (hc : ∀ (v : V) (f : V →ₗ[E] E), Continuous (fun g : Γ => f (ρ g v))) :
    (∀ g h : Γ, Commute (ρ g) (ρ h)) ∧
      ∀ g ∈ closure (commutator Γ : Set Γ), ρ g = 1 := by
  let R : Γ →* (Module.End E V)ˣ := MonoidHom.toHomUnits ρ
  have extend (g : Γ) (hu : Commute (ρ g) (ρ u)) (h : Γ) : Commute (ρ g) (ρ h) := by
    change ρ g * ρ h = ρ h * ρ g
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff E _).mp
    intro f
    rw [map_sub, sub_eq_zero]
    have ha : Set.EqOn (fun x => (f.comp (ρ g)) (ρ x v))
        (fun x => f (ρ x (ρ g v))) {x : Γ | ∃ (i : I) (n : ℤ), x = i.val * u ^ n} := by
      rintro x ⟨i, n, rfl⟩
      have hu' : Commute (R g) (R u) := Units.ext hu.eq
      have hi' : Commute (R g) (R i.val) := Units.ext (hcent g i).eq
      have hm : Commute (R g) (R (i.val * u ^ n)) := by
        rw [map_mul, map_zpow]
        exact hi'.mul_right (hu'.zpow_right n)
      have he : Commute (ρ g) (ρ (i.val * u ^ n)) := congrArg Units.val hm.eq
      exact congrArg (fun A : Module.End E V => f (A v)) he.eq
    exact ha.closure (hc v (f.comp (ρ g))) (hc (ρ g v) f) (hd h)
  have hu := extend u (Commute.refl _)
  have hall (g h : Γ) := extend g (hu g).symm h
  refine ⟨hall, ?_⟩
  have hker : commutator Γ ≤ R.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    have he : Commute (R g) (R h) := Units.ext (hall g h).eq
    rw [MonoidHom.mem_ker, map_commutatorElement, he.commutator_eq]
  intro g hg
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro f
  rw [map_sub, sub_eq_zero]
  have ha : Set.EqOn (fun x => f (ρ x v)) (fun _ => f v) (commutator Γ : Set Γ) := by
    intro x hx
    have he : R x = 1 := hker hx
    have hr : ρ x = 1 := congrArg Units.val he
    exact congrArg (fun A : Module.End E V => f (A v)) hr
  exact ha.closure (hc v f) continuous_const hg

end Ex4

set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.V4ExTameGeometricInertiaDescent : (by
  classical
  exact
    ∀ (k E V J Γ : Type) [Field k] [Fintype k] [Field E] [CharZero E] [IsAlgClosed E]
      [TopologicalSpace E] [T2Space E] [AddCommGroup V] [Module E V]
      [FiniteDimensional E V] [Fintype J] [Group Γ] [TopologicalSpace Γ]
      [IsTopologicalGroup Γ] (I : Subgroup Γ) (r : I →* kˣ) (F : kˣ → Γ)
      (μ : kˣ →* Eˣ) (w : J → ℤ) (j₀ : J) (ρ : Representation E Γ V),
    let stable := fun U : Submodule E V => ∀ g : Γ, ∀ x ∈ U, ρ g x ∈ U
    let t := fun z : kˣ => LinearMap.trace E V (ρ (F z))
    5 < Fintype.card k → Function.Injective μ →
    w j₀ = -2 → (∀ j, j ≠ j₀ → -1 ≤ w j ∧ w j ≤ 2) →
    Function.Surjective r →
    (∀ i j : I, Commute i j) →
    (∀ (g : Γ) (i : I), ∃ j : I, g * i.val * g⁻¹ = j.val ∧ r j = r i) →
    Dense {g : Γ | ∃ (i : I) (n : ℤ), g = i.val * F 1 ^ n} →
    (∀ z : kˣ, ∃ i : I, r i = z ∧ F z * (F 1)⁻¹ * i.val ∈ closure (commutator Γ : Set Γ)) →
    (∀ (v : V) (f : V →ₗ[E] E), Continuous (fun g : Γ => f (ρ g v))) →
    (∀ U, stable U → ∃ W, stable W ∧ IsCompl U W) →
    (∀ i : I, LinearMap.trace E V (ρ i.val) = ∑ j, (μ (r i) : E) ^ w j) →
    (∀ g h : Γ, Commute (ρ g) (ρ h)) ∧
    (∃ σ : Representation E kˣ V,
      (∀ i : I, ρ i.val = σ (r i)) ∧
      (∀ z : kˣ, LinearMap.trace E V (σ z) = ∑ j, (μ z : E) ^ w j) ∧
      (∀ z : kˣ, Commute (ρ (F 1)) (σ z)) ∧
      ∀ z : kˣ, ρ (F z) = ρ (F 1) * σ z⁻¹) ∧
    (∑ z : kˣ, ((μ z : E) ^ (-2 : ℤ)) * t z) ≠ 0 ∧
    ∃ z : kˣ, t z ≠ t 1) := by
  classical
  intro k E V J Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I r F μ w j₀ ρ stable t hk hμ hw hb hr hi hn hd hf hc hss ht
  let N := r.ker.map I.subtype
  have hn' (i : N) : ∃ j : I, r j = 1 ∧ j.val = i.val := i.property
  have hc' : ∀ i j : N, Commute i j := by
    intro i j
    obtain ⟨s, _, hs⟩ := hn' i
    obtain ⟨u, _, hu⟩ := hn' j
    apply Subtype.ext
    change i.val * j.val = j.val * i.val
    rw [← hs, ← hu]
    exact congrArg Subtype.val (hi s u).eq
  have hnormal : ∀ (g : Γ) (i : N), ∃ j : N, g * i.val * g⁻¹ = j.val := by
    intro g i
    obtain ⟨s,hs,hse⟩ := hn' i
    obtain ⟨u,hu,hue⟩ := hn g s
    exact ⟨⟨u.val, ⟨u,hue.trans hs,rfl⟩⟩, hse ▸ hu⟩
  have hu (i : N) : IsNilpotent (ρ i.val - 1) := by
    obtain ⟨s,hs,hse⟩ := hn' i
    apply Ex4.nilFromTraces
    intro m
    rw [← hse, ← map_pow, ← Subgroup.coe_pow, ht, map_pow, hs, one_pow]
    simpa using (ht 1).symm
  have hkill := Ex4.kill E V Γ N ρ hc' hnormal hss hu
  have same (a b : I) (h : r a = r b) : ρ a.val = ρ b.val := by
    have hx : a.val * b.val⁻¹ ∈ N :=
      ⟨a*b⁻¹, show r (a*b⁻¹) = 1 by rw [map_mul,map_inv,h,mul_inv_cancel], rfl⟩
    calc
      ρ a.val = ρ (a.val * b.val⁻¹) * ρ b.val := by rw [← map_mul, inv_mul_cancel_right]
      _ = _ := by rw [show ρ (a.val*b.val⁻¹) = 1 from hkill ⟨_,hx⟩, one_mul]
  have hcent (g : Γ) (i : I) : Commute (ρ g) (ρ i.val) := by
    obtain ⟨j,hj,he⟩ := hn g i
    show ρ g * ρ i.val = ρ i.val * ρ g
    rw [← map_mul, (mul_inv_eq_iff_eq_mul.mp hj), map_mul, same j i he]
  obtain ⟨hall,hder⟩ := Ex4.dense E V Γ I (F 1) ρ hcent hd hc
  choose s hs using hr
  let σ : Representation E kˣ V := {
    toFun := fun z => ρ (s z).val
    map_one' := (same (s 1) 1 ((hs 1).trans (map_one r).symm)).trans (map_one ρ)
    map_mul' := fun z v => (same (s (z*v)) (s z*s v) (by rw [hs,map_mul,hs,hs])).trans
      (map_mul ρ _ _) }
  have ha (i : I) : ρ i.val = σ (r i) := same i _ (hs _).symm
  have ht' (z : kˣ) : LinearMap.trace E V (σ z) = ∑ j, (μ z : E) ^ w j := by
    change LinearMap.trace E V (ρ (s z).val) = _
    rw [ht, hs]
  have hco (z) : Commute (ρ (F 1)) (σ z) := hall _ _
  have hF (z) : ρ (F z) = ρ (F 1) * σ z⁻¹ := by
    obtain ⟨i,hi',hh⟩ := hf z
    have h1 := hder _ hh
    change ρ (F z * (F 1)⁻¹ * i.val) = 1 at h1
    rw [← hi', ← map_inv, ← ha, hi']
    rw [(hall _ _).eq, ← map_mul]
    calc
      _ = ρ (F z * (F 1)⁻¹ * i.val) * ρ ((i⁻¹ : I).val * F 1) := by
        rw [← map_mul, Subgroup.coe_inv]
        congr 1
        group
      _ = _ := by rw [h1, one_mul]
  let e := LinearEquiv.ofBijective (ρ (F 1)) (ρ.apply_bijective _)
  have hfin := (Conjectures.LanglandsBridges.V3LevelTameFrobeniusTraceObstruction
    k E V J μ w j₀ σ e hk hμ hw hb ht' hco).2.2
  have he : t = (fun z => LinearMap.trace E V (e.toLinearMap * σ z⁻¹)) := by
    funext z
    exact congrArg (LinearMap.trace E V) (hF z)
  refine ⟨hall, ⟨σ,ha,ht',hco,hF⟩, ?_⟩
  rw [he]
  exact hfin
