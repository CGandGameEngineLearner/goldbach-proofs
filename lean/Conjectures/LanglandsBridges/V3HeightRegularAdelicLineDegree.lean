import Mathlib
import Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V3HeightRegularAdelicLineDegree : (by
  classical
  exact
    ∀ (S K A : Type) [Field K] [CommRing A] [Algebra K A]
      (F : S → Type) [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
      [∀ v, TopologicalSpace (F v)] [∀ v, IsTopologicalRing (F v)]
      (O : ∀ v, Subring (F v)) (ν : ∀ v, F v → ℤ)
      (G : S → Type) [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
      [∀ v, IsTopologicalGroup (G v)] (U : ∀ v, Subgroup (G v))
      [Fact (∀ v, IsOpen (U v : Set (G v)))]
      (X : Finset A) (ev : ∀ v, G v → A →ₐ[K] F v)
      (n : ℕ) (a : Matrix (Fin n) (Fin n) A)
      (ρ : ∀ v, G v →* Matrix (Fin n) (Fin n) (F v)),
    let H := RestrictedProduct G (fun v => (U v : Set (G v))) Filter.cofinite
    let R := fun v (g : H) => ρ v (g v)
    let total := fun D : S →₀ ℤ => D.sum (fun _ z => z)
    (∀ v, IsOpen (O v : Set (F v))) →
    (∀ v x, x ∈ O v ↔ 0 ≤ ν v x) → (∀ v, ν v 0 = 0) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν v x) (ν v y) ≤ ν v (x+y)) →
    (∀ c : K, ∃ D : S →₀ ℤ, total D = 0 ∧ ∀ v, ν v (algebraMap K (F v) c) = D v) →
    Algebra.adjoin K (X : Set A) = ⊤ →
    (∀ v, ∀ x ∈ X, Continuous (fun g => ev v g x)) →
    (∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ∀ x ∈ X, ev v g x ∈ O v) →
    (∀ v g i j, ρ v g i j = ev v g (a i j)) →
    (∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ∀ i j, ρ v g i j ∈ O v) ∧
    (∃ J : Subgroup H, IsOpen (J : Set H) ∧
      ∀ g : H, (g ∈ J ↔ ∀ v i j, R v g i j ∈ O v ∧ R v g⁻¹ i j ∈ O v)) ∧
    (∀ C : Set H, IsCompact C → ∃ E : S →₀ ℕ,
      ∀ g ∈ C, ∀ v i j, -(E v : ℤ) ≤ ν v (R v g i j) ∧ -(E v : ℤ) ≤ ν v (R v g⁻¹ i j)) ∧
    ∀ (Q : Subgroup H) (o : Fin n), (∀ g ∈ Q, ∀ v j, j ≠ o → R v g o j = 0) →
      ∃ D : Q →* Multiplicative (S →₀ ℤ),
        (∀ g : Q, ∀ v, (D g).toAdd v = ν v (R v g.val o o)) ∧
        IsLocallyConstant (fun g : Q => total (D g).toAdd) ∧
        (∀ g : Q, (∃ c : K, ∀ v, R v g.val o o = algebraMap K (F v) c) → total (D g).toAdd = 0) ∧
        (∀ J : Subgroup Q, IsCompact (J : Set Q) → ∀ g ∈ J, D g = 1)) := by
  classical
  intro S K A _ _ _ F _ _ _ _ O ν G _ _ _ U hU X ev n a ρ H R total hO hv h0 hm ha hc hX hcont hgood he
  have reg (x : A) : (∀ v, Continuous (fun g => ev v g x)) ∧
      (∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ev v g x ∈ O v) := by
    have hx : x ∈ Algebra.adjoin K (X : Set A) := by rw [hX]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨fun v => hcont v x hx, hgood.mono fun v h g hg => h g hg x hx⟩
    | algebraMap c =>
      obtain ⟨D,_,e⟩ := hc c
      constructor
      · intro v
        simp only [AlgHom.commutes]
        exact continuous_const
      · filter_upwards [D.support.eventually_cofinite_notMem] with v hv'
        intro g _
        rw [AlgHom.commutes,hv,e,Finsupp.notMem_support_iff.mp hv']
    | add x y _ _ ix iy =>
      constructor
      · intro v
        simp only [map_add]
        exact (ix.1 v).add (iy.1 v)
      · filter_upwards [ix.2,iy.2] with v vx vy
        intro g hg
        rw [map_add]
        exact (O v).add_mem (vx g hg) (vy g hg)
    | mul x y _ _ ix iy =>
      constructor
      · intro v
        simp only [map_mul]
        exact (ix.1 v).mul (iy.1 v)
      · filter_upwards [ix.2,iy.2] with v vx vy
        intro g hg
        rw [map_mul]
        exact (O v).mul_mem (vx g hg) (vy g hg)
  have good : ∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ∀ i j, ρ v g i j ∈ O v := by
    have h : ∀ᶠ v in Filter.cofinite, ∀ i j, ∀ g ∈ U v, ev v g (a i j) ∈ O v :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (reg (a i j)).2
    filter_upwards [h] with v e
    intro g hg i j
    rw [he]
    exact e i j g hg
  have rm (v : S) (g h : H) : R v (g*h) = R v g * R v h := map_mul (ρ v) (g v) (h v)
  have ro (v : S) : R v 1 = 1 := map_one (ρ v)
  let P := fun g : H => ∀ v i j, R v g i j ∈ O v
  have p1 : P 1 := by
    intro v i j
    rw [ro,Matrix.one_apply]
    split
    · exact (O v).one_mem
    · exact (O v).zero_mem
  have pm (g h : H) (hg : P g) (hh : P h) : P (g*h) := by
    intro v i j
    rw [rm,Matrix.mul_apply]
    exact (O v).sum_mem fun k _ => (O v).mul_mem (hg v i k) (hh v k j)
  let J : Subgroup H :=
    { carrier := {g | P g ∧ P g⁻¹}
      one_mem' := ⟨p1, by simpa using p1⟩
      mul_mem' := by
        rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
        exact ⟨pm _ _ hg hh, by rw [mul_inv_rev]; exact pm _ _ hh' hg'⟩
      inv_mem' := by
        rintro g ⟨hg,hg'⟩
        exact ⟨hg',by rw [inv_inv]; exact hg⟩ }
  have pn : ∀ᶠ g in nhds (1 : H), P g := by
    have eu : ∀ᶠ g in nhds (1 : H), ∀ v, g v ∈ U v :=
      (RestrictedProduct.isOpen_forall_mem (R := G) (A := fun v => (U v : Set (G v))) hU.out).mem_nhds
        (show (1 : H) ∈ {g : H | ∀ v, g v ∈ U v} from fun v => (U v).one_mem)
    let T := {v | ¬∀ g ∈ U v, ∀ i j, ρ v g i j ∈ O v}
    have ht : T.Finite := Filter.eventually_cofinite.mp good
    have ex : ∀ᶠ g in nhds (1 : H), ∀ v ∈ T, ∀ i j, R v g i j ∈ O v := by
      apply (Filter.eventually_all_finite ht).mpr
      intro v _
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      have ct : Continuous (fun g : H => R v g i j) := by
        simp only [R,he]
        have ce : Continuous (fun g : H => g v) := RestrictedProduct.continuous_eval v
        exact ((reg (a i j)).1 v).comp ce
      exact ct.continuousAt.eventually ((hO v).eventually_mem (p1 v i j))
    filter_upwards [eu,ex] with g ug eg
    intro v i j
    by_cases vt : v ∈ T
    · exact eg v vt i j
    · exact (not_not.mp vt) _ (ug v) i j
  have jo : IsOpen (J : Set H) := by
    apply J.isOpen_of_mem_nhds (g := 1)
    have ei : Filter.Tendsto (fun g : H => g⁻¹) (nhds 1) (nhds 1) := by
      simpa only [ContinuousAt, inv_one] using (continuous_inv : Continuous (fun g : H => g⁻¹)).continuousAt (x := 1)
    exact pn.and (ei.eventually pn)
  have pg (g : H) : ∀ᶠ v in Filter.cofinite, ∀ i j, R v g i j ∈ O v := by
    filter_upwards [good,g.2] with v e hg
    exact e _ hg
  have bound (C : Set H) (hC : IsCompact C) : ∃ E : S →₀ ℕ,
      ∀ g ∈ C, ∀ v i j, -(E v : ℤ) ≤ ν v (R v g i j) ∧ -(E v : ℤ) ≤ ν v (R v g⁻¹ i j) := by
    let M : ∀ v, Fin 1 → H →* Matrix (Fin n) (Fin n) (F v) :=
      fun v _ => {toFun := R v, map_one' := ro v, map_mul' := rm v}
    have hb : ∀ g : H, ∃ E : S →₀ ℕ, ∀ v (k : Fin 1) i j, -(E v : ℤ) ≤ ν v (M v k g i j) := by
      intro g
      let d := fun v (i j : Fin n) => (-ν v (R v g i j)).toNat
      let b := fun v => ∑ i, ∑ j, d v i j
      have fin : (Function.support b).Finite := by
        apply (Filter.eventually_cofinite.mp (pg g)).subset
        intro v hv' he'
        apply hv'
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        exact Int.toNat_eq_zero.mpr (neg_nonpos.mpr ((hv _ _).mp (he' i j)))
      refine ⟨Finsupp.ofSupportFinite b fin, fun v k i j => ?_⟩
      have d1 : d v i j ≤ ∑ l, d v i l :=
        Finset.single_le_sum (f := d v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have d2 : (∑ l, d v i l) ≤ b v :=
        Finset.single_le_sum (f := fun i => ∑ l, d v i l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have dd : (-ν v (R v g i j)).toNat ≤ b v := d1.trans d2
      change -(b v : ℤ) ≤ ν v (R v g i j)
      omega
    obtain ⟨E,e⟩ := fh_cpt F ν (fun v => ⟨h0 v,hm v,ha v⟩) M hb J jo
      (fun g hg v _ i j => (hv _ _).mp ((show P g ∧ P g⁻¹ from hg).1 v i j))
      _ (hC.union (hC.image (continuous_inv : Continuous (fun g : H => g⁻¹))))
    exact ⟨E,fun g hg v i j => ⟨e _ (Or.inl hg) v 0 i j,e _ (Or.inr ⟨g,hg,rfl⟩) v 0 i j⟩⟩
  refine ⟨good, ⟨J,jo,?_⟩,bound,?_⟩
  · intro g
    exact ⟨fun h v i j => ⟨h.1 v i j,h.2 v i j⟩,
      fun h => ⟨fun v i j => (h v i j).1,fun v i j => (h v i j).2⟩⟩
  · intro Q o hQ
    let l := fun (g : Q) (v : S) => R v g.val o o
    have lo (v : S) : l 1 v = 1 := by change R v 1 o o = 1; rw [ro,Matrix.one_apply_eq]
    have lm (g h : Q) (v : S) : l (g*h) v = l g v * l h v := by
      change R v (g.val*h.val) o o = _
      rw [rm,Matrix.mul_apply,Finset.sum_eq_single o]
      · intro j _ hj
        rw [hQ _ g.property v j hj,zero_mul]
      · simp
    have ln (g : Q) (v : S) : l g v ≠ 0 := by
      have e := lm g g⁻¹ v
      rw [mul_inv_cancel,lo] at e
      intro h
      rw [h,zero_mul] at e
      exact one_ne_zero e
    let d := fun g v => ν v (l g v)
    have dm (g h : Q) (v : S) : d (g*h) v = d g v + d h v := by
      unfold d
      rw [lm,hm _ _ _ (ln _ _) (ln _ _)]
    have dz (v : S) : d 1 v = 0 := by
      have e := dm 1 1 v
      rw [one_mul] at e
      omega
    have di (g : Q) (v : S) : d g⁻¹ v = -d g v := by
      have e := dm g g⁻¹ v
      rw [mul_inv_cancel,dz] at e
      omega
    have d0 (g : Q) (v : S) (x : R v g.val o o ∈ O v) (y : R v g.val⁻¹ o o ∈ O v) :
        d g v = 0 := by
      have e : 0 ≤ d g v := (hv _ _).mp x
      have e' : 0 ≤ d g⁻¹ v := (hv _ _).mp y
      rw [di] at e'
      omega
    have fin (g : Q) : (Function.support (d g)).Finite := by
      apply Filter.eventually_cofinite.mp
      filter_upwards [pg g.val,pg g.val⁻¹] with v e e'
      exact d0 g v (e o o) (e' o o)
    let D : Q →* Multiplicative (S →₀ ℤ) :=
      { toFun := fun g => Multiplicative.ofAdd (Finsupp.ofSupportFinite (d g) (fin g))
        map_one' := by
          change Finsupp.ofSupportFinite (d 1) _ = (0 : S →₀ ℤ)
          exact Finsupp.ext dz
        map_mul' := by
          intro g h
          change Finsupp.ofSupportFinite (d (g*h)) _ =
            Finsupp.ofSupportFinite (d g) _ + Finsupp.ofSupportFinite (d h) _
          exact Finsupp.ext (dm g h) }
    refine ⟨D,fun _ _ => rfl,?_,?_,?_⟩
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      have ct : Continuous (fun h : Q => h.val * g.val⁻¹) := continuous_subtype_val.mul continuous_const
      have ej : ∀ᶠ h : Q in nhds g, h.val*g.val⁻¹ ∈ J :=
        ct.continuousAt.eventually (jo.eventually_mem (by
          change g.val*g.val⁻¹ ∈ J
          rw [mul_inv_cancel]; exact J.one_mem))
      filter_upwards [ej] with h he'
      apply congrArg total
      ext v
      change d h v = d g v
      have ej' : P (h.val*g.val⁻¹) ∧ P (h.val*g.val⁻¹)⁻¹ := he'
      have e := d0 (h*g⁻¹) v (ej'.1 v o o) (ej'.2 v o o)
      rw [dm,di] at e
      omega
    · rintro g ⟨c,ec⟩
      obtain ⟨T,ht,et⟩ := hc c
      have eq : (D g).toAdd = T := by
        ext v
        change ν v (R v g.val o o) = T v
        rw [ec,et]
      rw [eq,ht]
    · intro M hM g hg
      obtain ⟨E,hE⟩ := bound _ (hM.image (continuous_subtype_val : Continuous (fun h : Q => h.val)))
      have dp (k : ℕ) (v : S) : d (g^k) v = (k : ℤ) * d g v := by
        induction k with
        | zero => simp [dz]
        | succ k ih => rw [pow_succ,dm,ih,Nat.cast_succ,add_mul,one_mul]
      change (D g).toAdd = (0 : S →₀ ℤ)
      ext v
      change d g v = 0
      let k := E v + 1
      have e := hE (g^k).val ⟨g^k,M.pow_mem hg k,rfl⟩ v o o
      change -(E v : ℤ) ≤ d (g^k) v ∧ -(E v : ℤ) ≤ d (g^k)⁻¹ v at e
      rw [di,dp] at e
      have ek : (k : ℤ) = (E v : ℤ) + 1 := by simp [k]
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have h' : d g v ≤ -1 := by omega
        nlinarith [(mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg k))]
      · have h' : 1 ≤ d g v := by omega
        nlinarith [(mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg k))]