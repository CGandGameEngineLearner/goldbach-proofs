import Mathlib

namespace LeviSC
open MeasureTheory
variable {E G V : Type} [Group E] [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : Representation ℂ E V)
noncomputable def O (u : V) := Submodule.span ℂ (Set.range fun x : E => ρ x u)
def St (U : Submodule ℂ V) := ∀ x : E, ∀ u ∈ U, ρ x u ∈ U
theorem gen (u : V) (x : E) : ρ x u ∈ O ρ u := Submodule.subset_span ⟨x,rfl⟩
theorem mem (u : V) : u ∈ O ρ u := by simpa using gen ρ u 1
theorem st (u : V) : St ρ (O ρ u) := by
  intro x y hy
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨g,rfl⟩ := hz; simpa [map_mul] using gen ρ u (x*g)
  | zero => simp
  | add _ _ _ _ h i => rw [map_add]; exact Submodule.add_mem _ h i
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
theorem sub {U : Submodule ℂ V} (s : St ρ U) {y} (h : y ∈ U) : O ρ y ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩; exact s x y h
theorem ort (unit : ∀ x u w, inner ℂ (ρ x u) (ρ x w) = inner ℂ u w)
    {U : Submodule ℂ V} (s : St ρ U) : St ρ Uᗮ := by
  intro x y hy u hu
  have e := unit x (ρ x⁻¹ u) y
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at e
  exact e.trans (hy _ (s _ _ hu))

variable [TopologicalSpace E] [IsTopologicalGroup E] (K : Subgroup E) (L : Submodule ℂ V)
  (hc : IsCompact (K : Set E)) (sm : ∀ u : V, IsLocallyConstant (fun x => ρ x u))
  (fx : ∀ u, u ∈ L ↔ ∀ k ∈ K, ρ k u = u)
  (unit : ∀ x u w, inner ℂ (ρ x u) (ρ x w) = inner ℂ u w)
include hc sm fx unit in
theorem avg (u : V) : ∃ y ∈ L, y ∈ O ρ u ∧ (∀ w ∈ L, inner ℂ y w = inner ℂ u w) ∧
    ∀ q : Module.Dual ℂ V, (∀ k ∈ K, q (ρ k u) = q u) → q y = q u := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let D := Set.range (fun k : K => ρ k.val u)
  have fin : D.Finite := ((sm u).comp_continuous (continuous_subtype_val : Continuous ((↑) : K → E))).range_finite
  letI := fin.fintype
  letI : Nonempty D := ⟨⟨_,⟨1,rfl⟩⟩⟩
  let n := (Fintype.card D : ℂ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let y := n⁻¹ • ∑ d : D, d.val
  have eval (q : Module.Dual ℂ V) (h : ∀ k ∈ K, q (ρ k u) = q u) : q y = q u := by
    have e (d : D) : q d.val = q u := by obtain ⟨k,hk⟩ := d.property; rw [← hk]; exact h _ k.property
    simp only [y,map_smul,map_sum,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
    exact inv_mul_cancel_left₀ hn _
  refine ⟨y,(fx y).mpr ?_,Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_),?_,eval⟩
  · intro k hk
    have act (a : K) (d : D) : ρ a.val d.val ∈ D := by
      obtain ⟨b,hb⟩ := d.property
      rw [← hb]; exact ⟨a*b,by simp [map_mul]⟩
    let e : D ≃ D := {
      toFun := fun d => ⟨_,act ⟨k,hk⟩ d⟩
      invFun := fun d => ⟨_,act (⟨k,hk⟩ : K)⁻¹ d⟩
      left_inv := by intro d; apply Subtype.ext; change ρ k⁻¹ (ρ k d.val) = d.val; rw [← mul_apply_eq_comp, ← map_mul]; simp
      right_inv := by intro d; apply Subtype.ext; change ρ k (ρ k⁻¹ d.val) = d.val; rw [← mul_apply_eq_comp, ← map_mul]; simp }
    unfold y; rw [map_smul,map_sum]; exact congrArg (n⁻¹ • ·) (Equiv.sum_comp e (fun d => d.val))
  · intro d _; obtain ⟨k,hk⟩ := d.property; rw [← hk]; exact gen ρ u _
  · intro w hw
    have e := eval (innerₛₗ ℂ w) (by
      intro k hk; change inner ℂ w (ρ k u) = inner ℂ w u
      simpa only [(fx w).mp hw k hk] using unit k w u)
    change inner ℂ w y = inner ℂ w u at e
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) e

include hc sm fx unit in
theorem splitFix [FiniteDimensional ℂ L] {U : Submodule ℂ V} (s : St ρ U) {v : V} (hv : v ∈ L) :
    ∃ w ∈ U ⊓ L, v - w ∈ Uᗮ := by
  let D := U ⊓ L
  letI : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le (show D ≤ L from inf_le_right)
  obtain ⟨w,hw,r,hr,e⟩ := Submodule.mem_sup.mp (show v ∈ D ⊔ Dᗮ by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  refine ⟨w,hw,?_⟩
  have er : v - w = r := by rw [← e]; abel
  intro u hu
  obtain ⟨y,hy,ho,eq,_⟩ := avg ρ K L hc sm fx unit u
  rw [← eq _ (L.sub_mem hv hw.2), er]; exact hr _ ⟨sub ρ s hu ho,hy⟩

include hc sm fx unit in
theorem extract [FiniteDimensional ℂ L] {d : V} (hd : d ∈ L) (hd0 : d ≠ 0) :
    ∃ w ∈ O ρ d, w ≠ 0 ∧ w ∈ L ∧ (∀ y ∈ O ρ w, y ≠ 0 → O ρ y = O ρ w) ∧ d-w ∈ (O ρ w)ᗮ := by
  classical
  let D := fun x : V => O ρ x ⊓ L
  have fd (x : V) : FiniteDimensional ℂ (D x) := Submodule.finiteDimensional_of_le (show D x ≤ L from inf_le_right)
  let P := fun n : ℕ => ∃ x ∈ O ρ d, x ≠ 0 ∧ x ∈ L ∧ Module.finrank ℂ (D x) = n
  have ex : ∃ n, P n := ⟨_,d,mem ρ d,hd0,hd,rfl⟩
  obtain ⟨x,hx,h0,hL,he⟩ := Nat.find_spec ex
  have sx := sub ρ (st ρ d) hx
  have detect (u y : V) (hy : y ∈ O ρ u) (h : u ∈ (O ρ y)ᗮ) : y = 0 := by
    have hh := sub ρ (ort ρ unit (st ρ y)) h hy
    exact inner_self_eq_zero.mp (hh y (mem ρ y))
  have irr (y) (hy : y ∈ O ρ x) (ny : y ≠ 0) : O ρ y = O ρ x := by
    have sy := sub ρ (st ρ x) hy
    obtain ⟨z,hz,hr⟩ := splitFix ρ K L hc sm fx unit (st ρ y) hL
    have nz : z ≠ 0 := by intro ez; rw [ez,sub_zero] at hr; exact ny (detect x y hy hr)
    have sz := sub ρ (st ρ y) hz.1
    have le : D z ≤ D x := inf_le_inf (sz.trans sy) le_rfl
    have eq : D z = D x := Submodule.eq_of_le_of_finrank_le le (he.le.trans (Nat.find_min' ex ⟨z,sx (sy hz.1),nz,hz.2,rfl⟩))
    have mx : x ∈ D z := eq.symm ▸ (show x ∈ D x from ⟨mem ρ x,hL⟩)
    exact le_antisymm sy (sub ρ (st ρ y) (sz mx.1))
  obtain ⟨w,hw,hr⟩ := splitFix ρ K L hc sm fx unit (st ρ x) hd
  have nw : w ≠ 0 := by intro ew; rw [ew,sub_zero] at hr; exact h0 (detect d x hx hr)
  refine ⟨w,sx hw.1,nw,hw.2,?_⟩
  rw [irr w hw.1 nw]; exact ⟨irr,hr⟩

theorem scalar [FiniteDimensional ℂ L] (w : V) (hw : w ∈ L) (nw : w ≠ 0)
    (irr : ∀ y ∈ O ρ w, y ≠ 0 → O ρ y = O ρ w) (g : E)
    (comm : ∀ x y, y ∈ O ρ w → ρ g (ρ x y) = ρ x (ρ g y))
    (pres : ∀ y ∈ O ρ w, y ∈ L → ρ g y ∈ L) :
    ∃ c : ℂ, ∀ y ∈ O ρ w, ρ g y = c • y := by
  let D := O ρ w ⊓ L
  letI : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le (show D ≤ L from inf_le_right)
  letI : Nontrivial D := ⟨⟨⟨w,mem ρ w,hw⟩,0,fun e => nw (congrArg Subtype.val e)⟩⟩
  let f : Module.End ℂ D := ((ρ g).comp D.subtype).codRestrict D (fun y => ⟨st ρ w g _ y.property.1,pres _ y.property.1 y.property.2⟩)
  obtain ⟨c,hc'⟩ := Module.End.exists_eigenvalue f
  obtain ⟨y,hy,ny⟩ := hc'.exists_hasEigenvector
  have ey : ρ g y.val = c • y.val := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
  refine ⟨c,?_⟩
  rw [← irr y.val y.property.1 (fun e => ny (Subtype.ext e))]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h; rw [comm x _ y.property.1,ey,map_smul]
  | zero => simp
  | add _ _ _ _ h i => rw [map_add,h,i,smul_add]
  | smul a _ _ h => rw [map_smul,h,smul_comm]

theorem descendKer (p : E →* G) (Γ : Subgroup E) (S : Set E) (F : E → ℂ)
    (ct : Continuous F) (cen : p.ker ≤ Subgroup.center E)
    (cl : p.ker ≤ (Subgroup.closure (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S)).topologicalClosure)
    (ga : ∀ γ ∈ Γ, ∀ x, F (γ*x) = F x) (kk : ∀ k ∈ K, ∀ x, F (x*k) = F x)
    (ss : ∀ s ∈ S, ∀ x, F (x*s) = F x) : ∀ z ∈ p.ker, ∀ x, F (x*z) = F x := by
  let H : Subgroup E := {
    carrier := {z | ∀ x, F (x*z) = F x}
    one_mem' := by intro x; simp
    mul_mem' := by intro a b ha hb x; rw [← mul_assoc,hb,ha]
    inv_mem' := by intro a ha x; simpa using (ha (x*a⁻¹)).symm }
  have hg : ((Γ ⊓ p.ker : Subgroup E) : Set E) ⊆ (H : Set E) :=
    fun z hz x => (congrArg F (Subgroup.mem_center_iff.mp (cen hz.2) x)).trans (ga z hz.1 x)
  let B := ((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S
  have hk : (K : Set E) ⊆ (H : Set E) := fun k h => kk k h
  have hs : S ⊆ (H : Set E) := fun s h => ss s h
  have inc : B ⊆ (H : Set E) := Set.union_subset (Set.union_subset hg hk) hs
  have h : Subgroup.closure B ≤ H := by
    change sInf {U : Subgroup E | B ⊆ (U : Set E)} ≤ H
    exact sInf_le inc
  intro z hz x
  have closed : IsClosed {t : E | F (x*t) = F x} :=
    isClosed_eq (ct.comp ((continuous_const : Continuous fun _ : E => x).mul continuous_id)) continuous_const
  have i : (Subgroup.closure B : Set E) ⊆ {t : E | F (x*t) = F x} := fun t ht => (h ht : t ∈ H) x
  exact closure_minimal i closed (cl hz)

include hc sm fx unit in
theorem liftVec [FiniteDimensional ℂ L] (v : V) (ℓ : Module.Dual ℂ V)
    (ne : (fun x => ℓ (ρ x v)) ≠ 0)
    (kk : ∀ k ∈ K, ∀ x, ℓ (ρ (x*k) v) = ℓ (ρ x v)) :
    ∃ w ∈ O ρ v, w ≠ 0 ∧ w ∈ L ∧
      (∀ y ∈ O ρ w, ∀ u ∈ O ρ v, (fun x => ℓ (ρ x u)) = 0 → inner ℂ u y = 0) ∧
      (∀ y ∈ O ρ w, y ≠ 0 → O ρ y = O ρ w) ∧
      ∀ R : Module.End ℂ V, (∀ U, St ρ U → ∀ y ∈ U, R y ∈ U) →
        (∀ x, ℓ (ρ x (R v)) = 0) → R w = 0 := by
  classical
  let C : V →ₗ[ℂ] (E → ℂ) := LinearMap.pi fun x => ℓ.comp (ρ x)
  let N := O ρ v ⊓ C.ker
  have sn : St ρ N := by
    intro g u hu
    refine ⟨st ρ v g u hu.1,LinearMap.mem_ker.mpr ?_⟩
    funext x; change ℓ (ρ x (ρ g u)) = 0
    rw [← mul_apply_eq_comp,← map_mul]; exact congrFun (LinearMap.mem_ker.mp hu.2) (x*g)
  obtain ⟨m,hm,mo,_,ev⟩ := avg ρ K L hc sm fx unit v
  have cm : C m = C v := by
    funext x; apply ev (ℓ.comp (ρ x)); intro k hk; simpa [map_mul] using kk k hk x
  obtain ⟨r,hr,hd⟩ := splitFix ρ K L hc sm fx unit sn hm
  let d := m-r
  have dv : d ∈ O ρ v := (O ρ v).sub_mem mo hr.1.1
  have cd : C d = C v := by rw [show d = m-r from rfl,map_sub,cm,LinearMap.mem_ker.mp hr.1.2,sub_zero]
  have nd : d ≠ 0 := by intro e; apply ne; change C v = 0; rw [← cd,e,map_zero]
  obtain ⟨w,hw,nw,wl,irr,per⟩ := extract ρ K L hc sm fx unit (show d ∈ L from L.sub_mem hm hr.2) nd
  have dn := sub ρ (ort ρ unit sn) (show d ∈ Nᗮ from hd)
  have wn := sub ρ (ort ρ unit sn) (dn hw)
  have wv := sub ρ (st ρ v) dv hw
  refine ⟨w,wv,nw,wl,fun y hy u hu h => wn hy u ⟨hu,LinearMap.mem_ker.mpr h⟩,irr,?_⟩
  intro R stable hz
  have rd : R d ∈ N := by
    refine ⟨stable _ (st ρ v) _ dv,LinearMap.mem_ker.mpr ?_⟩
    have h : d-v ∈ N := ⟨(O ρ v).sub_mem dv (mem ρ v),LinearMap.mem_ker.mpr (by rw [map_sub,cd,sub_self])⟩
    have e := LinearMap.mem_ker.mp (stable N sn _ h).2
    rw [map_sub,map_sub,show C (R v) = 0 from funext hz,sub_zero] at e; exact e
  have er : R d = 0 := inner_self_eq_zero.mp ((stable _ (ort ρ unit sn) _ hd) _ rd)
  have h := stable _ (ort ρ unit (st ρ w)) _ per
  rw [map_sub,er,zero_sub,Submodule.neg_mem_iff] at h
  exact inner_self_eq_zero.mp (h _ (stable _ (st ρ w) _ (mem ρ w)))

theorem char (p : E →* G) (sur : Function.Surjective p) (w : V) (nw : w ≠ 0)
    (wl : w ∈ L) [FiniteDimensional ℂ L] (fixL : ∀ u, u ∈ L ↔ ∀ k ∈ K, ρ k u = u)
    (irr : ∀ y ∈ O ρ w, y ≠ 0 → O ρ y = O ρ w)
    (ker : ∀ y ∈ O ρ w, ∀ z ∈ p.ker, ρ z y = y)
    (T : Subgroup E) (ξ : T →* ℂˣ) (a b : ℕ)
    (powT : ∀ z : Subgroup.center G, z.val ^ a ∈ T.map p)
    (et : ∀ t : T, ξ t ^ b = 1 ∧ ρ t.val w = (ξ t : ℂ) • w) :
    ∃ ω : Subgroup.center G →* ℂˣ, (∀ z, ω z ^ (a*b) = 1) ∧
      (∀ (z : Subgroup.center G) g, p g = z.val → ∀ y ∈ O ρ w, ρ g y = (ω z : ℂ) • y) ∧
      ∀ (t : T) (z : Subgroup.center G), p t.val = z.val → ω z = ξ t := by
  classical
  have same (g h : E) (e : p g = p h) (y) (hy : y ∈ O ρ w) : ρ g y = ρ h y := by
    have q := ker y hy (h⁻¹*g) (by simp [MonoidHom.mem_ker,e])
    have eh := congrArg (ρ h) q
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at eh
    exact eh
  have ex (z : Subgroup.center G) : ∃ c : ℂˣ, ∀ g, p g = z.val → ∀ y ∈ O ρ w, ρ g y = (c : ℂ) • y := by
    obtain ⟨g,hg⟩ := sur z.val
    have comm (x y) (hy : y ∈ O ρ w) : ρ g (ρ x y) = ρ x (ρ g y) := by
      rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
      exact same _ _ (by rw [map_mul,map_mul,hg,Subgroup.mem_center_iff.mp z.property (p x)]) y hy
    obtain ⟨c,e⟩ := scalar ρ L w wl nw irr g comm (by
      intro y hy ly; apply (fixL _).mpr; intro k hk; rw [← comm k y hy,(fixL y).mp ly k hk])
    have cn : c ≠ 0 := by
      intro h; have q := e w (mem ρ w); rw [h,zero_smul] at q
      have er := congrArg (ρ g⁻¹) q
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at er
      exact nw er
    exact ⟨Units.mk0 c cn,fun x hx y hy => (same x g (hx.trans hg.symm) y hy).trans (e y hy)⟩
  choose c ec using ex
  have uniq (z : Subgroup.center G) (g) (hp : p g = z.val) (r : ℂˣ) (h : ρ g w = (r : ℂ) • w) : c z = r :=
    Units.ext (smul_left_injective ℂ nw ((ec z g hp w (mem ρ w)).symm.trans h))
  let ω : Subgroup.center G →* ℂˣ := {
    toFun := c
    map_one' := uniq 1 1 (map_one p) 1 (by simp)
    map_mul' := by
      intro x y; obtain ⟨g,hg⟩ := sur x.val; obtain ⟨h,hh⟩ := sur y.val
      apply uniq _ (g*h) (by rw [map_mul,hg,hh]; rfl)
      rw [map_mul,mul_apply_eq_comp,ec x g hg _ (gen ρ w h),ec y h hh w (mem ρ w),← mul_smul]; rfl }
  have extT (t : T) (z : Subgroup.center G) (e : p t.val = z.val) : ω z = ξ t := uniq z t.val e _ (et t).2
  refine ⟨ω,?_,ec,extT⟩
  intro z; obtain ⟨t,ht,e⟩ := powT z
  rw [pow_mul,← map_pow,extT ⟨t,ht⟩ (z^a) e]; exact (et ⟨t,ht⟩).1

theorem cusp (ℓ : Module.Dual ℂ V) (v : V) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (u : Y → E)
    (h : ∀ x, Integrable (fun y => ℓ (ρ (u y*x) v)) μ ∧ (∫ y, ℓ (ρ (u y*x) v) ∂μ) = 0)
    (z) (hz : z ∈ O ρ v) : Integrable (fun y => ℓ (ρ (u y) z)) μ ∧ (∫ y, ℓ (ρ (u y) z) ∂μ) = 0 := by
  induction hz using Submodule.span_induction with
  | mem _ e => obtain ⟨x,rfl⟩ := e; simpa only [map_mul,mul_apply_eq_comp] using h x
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add]; exact ⟨ha.1.add hb.1,by rw [integral_add ha.1 hb.1,ha.2,hb.2,add_zero]⟩
  | smul c a _ ha =>
    simp only [map_smul,smul_eq_mul]; exact ⟨ha.1.const_mul c,by rw [integral_const_mul,ha.2,mul_zero]⟩

end LeviSC
open LeviSC MeasureTheory

theorem Conjectures.LanglandsBridges.V3LeviSingleLevelCentralCoefficientDescent : (by
  classical
  exact
    ∀ (E G V : Type) [Group E] [Group G]
      [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G] [IsTopologicalGroup G]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (p : E →* G) (Γ K T : Subgroup E) (S : Set E)
      (ρ : Representation ℂ E V) (v : V) (ℓ : Module.Dual ℂ V)
      (ξ : T →* ℂˣ) (a b : ℕ),
    let coeff := fun (u : V) (x : E) => ℓ (ρ x u)
    let F := coeff v
    let tr := fun (g : G) (f : G → ℂ) x => f (x*g)
    let orbit := fun u : V => Submodule.span ℂ (Set.range fun x : E => ρ x u)
    let spanG := fun f : G → ℂ => Submodule.span ℂ (Set.range fun g => tr g f)
    let fixed := fun u : V => ∀ k ∈ K, ρ k u = u
    Function.Surjective p → Topology.IsQuotientMap p →
    IsCompact (K : Set E) → IsOpen (K : Set E) →
    p.ker ≤ Subgroup.center E →
    p.ker ≤ (Subgroup.closure (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S)).topologicalClosure →
    (∀ x u w, inner ℂ (ρ x u) (ρ x w) = inner ℂ u w) →
    (∀ u : V, IsLocallyConstant (fun x => ρ x u)) →
    (∃ L : Submodule ℂ V, FiniteDimensional ℂ L ∧ ∀ u, (u ∈ L ↔ fixed u)) →
    F ≠ 0 → (∀ γ ∈ Γ, ∀ x, F (γ*x) = F x) →
    (∀ k ∈ K, ∀ x, F (x*k) = F x) → (∀ s ∈ S, ∀ x, F (x*s) = F x) →
    0 < a → 0 < b → T.map p ≤ Subgroup.center G →
    (∀ z : Subgroup.center G, z.val ^ a ∈ T.map p) →
    (∀ t : T, ξ t ^ b = 1 ∧ ∀ x, F (x*t.val) = (ξ t : ℂ) * F x) →
    ∃ (w : V) (h : G → ℂ) (ω : Subgroup.center G →* ℂˣ),
      let W := orbit w
      let A := spanG h
      w ∈ orbit v ∧ w ≠ 0 ∧ fixed w ∧ h ≠ 0 ∧ h ∘ p = coeff w ∧
      (∀ y ∈ W, ∀ u ∈ orbit v, coeff u = 0 → inner ℂ u y = 0) ∧
      (∀ y ∈ W, ∀ z ∈ p.ker, ρ z y = y) ∧
      (∀ y ∈ W, y ≠ 0 → orbit y = W) ∧
      (∀ j ∈ K.map p, tr j h = h) ∧
      (∀ f ∈ A, IsLocallyConstant (fun g : G => tr g f) ∧
        (∀ γ ∈ Γ.map p, ∀ x, f (γ*x) = f x) ∧ (f ≠ 0 → spanG f = A)) ∧
      (∀ z : Subgroup.center G, ω z ^ (a*b) = 1 ∧ ∀ f ∈ A, tr z.val f = (ω z : ℂ) • f) ∧
      (∀ (t : T) (z : Subgroup.center G), p t.val = z.val → ω z = ξ t) ∧
      (∀ (n : ℕ) (r : Fin n → E) (c : Fin n → ℂ) (eigen : ℂ),
        (∀ x, ∑ i, c i * F (x*r i) = eigen * F x) →
        (∑ i, c i • ρ (r i) w) = eigen • w ∧
        ∀ x, ∑ i, c i * h (x*p (r i)) = eigen * h x) ∧
      ∀ (Y : Type) [MeasurableSpace Y] (μ : MeasureTheory.Measure Y) (u : Y → E),
        (∀ x, MeasureTheory.Integrable (fun y => F (u y*x)) μ ∧
          (∫ y, F (u y*x) ∂μ) = 0) →
        ∀ f ∈ A, ∀ x, MeasureTheory.Integrable (fun y => f (p (u y)*x)) μ ∧
          (∫ y, f (p (u y)*x) ∂μ) = 0) := by
  classical
  intro E G V _ _ _ _ _ _ _ _ p Γ K T S ρ v ℓ ξ a b coeff F tr orbit spanG fixed sur quot hc _ cen cl unit sm fin ne ga kk ss _ _ _ powT et
  obtain ⟨L,fd,fx⟩ := fin
  obtain ⟨w,wv,nw,wl,orth,irr,liftR⟩ := liftVec ρ K L hc sm fx unit v ℓ ne kk
  have act (g : E) (c : ℂ) (h : ∀ x, F (x*g) = c * F x) : ρ g w = c • w := by
    apply sub_eq_zero.mp
    refine liftR (ρ g - c • LinearMap.id) ?_ ?_
    · intro U s y hy; exact U.sub_mem (s g y hy) (U.smul_mem c hy)
    · intro x; simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (by simpa only [F,coeff,map_mul,mul_apply_eq_comp] using h x)
  have ct : Continuous F := ((sm v).comp ℓ).continuous
  have kz := descendKer K p Γ S F ct cen cl ga kk ss
  have ker (y) (hy : y ∈ O ρ w) (z) (hz : z ∈ p.ker) : ρ z y = y := by
    have zw : ρ z w = w := by simpa using act z 1 (by simpa using kz z hz)
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,rfl⟩ := h
      rw [← mul_apply_eq_comp,← map_mul,← Subgroup.mem_center_iff.mp (cen hz) x,map_mul,mul_apply_eq_comp,zw]
    | zero => simp
    | add _ _ _ _ h i => rw [map_add,h,i]
    | smul _ _ _ h => rw [map_smul,h]
  obtain ⟨ω,ord,sc,extT⟩ := LeviSC.char ρ K L p sur w nw wl fx irr ker T ξ a b powT
    (fun t => ⟨(et t).1,act _ _ (et t).2⟩)
  let σ := Function.surjInv sur
  have hσ (x : G) : p (σ x) = x := Function.surjInv_eq sur x
  let D : V →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun x => ℓ.comp (ρ (σ x))
  have ev (y) (hy : y ∈ O ρ w) (x : E) : D y (p x) = coeff y x := by
    have e := ker y hy (x⁻¹ * σ (p x)) (by simp [MonoidHom.mem_ker,hσ])
    have q := congrArg (ρ x) e
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at q
    exact congrArg ℓ q
  have transD (y) (hy : y ∈ O ρ w) (g : E) : D (ρ g y) = tr (p g) (D y) := by
    funext x; obtain ⟨x,rfl⟩ := sur x
    change D (ρ g y) (p x) = D y (p x * p g)
    rw [ev _ (st ρ w g y hy),← map_mul,ev y hy]; simp [coeff,map_mul]
  have image (y) (hy : y ∈ O ρ w) : (O ρ y).map D = spanG (D y) := by
    unfold O spanG; rw [Submodule.map_span,← Set.range_comp]
    congr 1; ext f; constructor
    · rintro ⟨g,rfl⟩; exact ⟨p g,(transD y hy g).symm⟩
    · rintro ⟨g,rfl⟩; obtain ⟨x,rfl⟩ := sur g; exact ⟨x,transD y hy x⟩
  have mw := mem ρ w
  have rep (f) (hf : f ∈ spanG (D w)) : ∃ y ∈ O ρ w, D y = f := by rw [← image w mw] at hf; exact hf
  have sv := LeviSC.sub ρ (st ρ v) wv
  have comp : D w ∘ p = coeff w := funext (ev w mw)
  have hn : D w ≠ 0 := by
    intro e; exact nw (inner_self_eq_zero.mp (orth w mw w wv (comp.symm.trans (congrArg (fun f : G → ℂ => f ∘ p) e))))
  refine ⟨w,D w,ω,wv,nw,(fx w).mp wl,hn,comp,orth,ker,irr,?_,?_,?_,extT,?_,?_⟩
  · rintro _ ⟨k,hk,rfl⟩; rw [← transD w mw,(fx w).mp wl k hk]
  · intro f hf; obtain ⟨y,hy,rfl⟩ := rep f hf
    refine ⟨?_,?_,?_⟩
    · intro U; apply quot.isOpen_preimage.mp
      have e : (fun g => tr g (D y)) ∘ p = D ∘ (fun x => ρ x y) := funext fun x => (transD y hy x).symm
      rw [← Set.preimage_comp,e]; exact sm y (D ⁻¹' U)
    · rintro _ ⟨g,hg,rfl⟩ x; obtain ⟨x,rfl⟩ := sur x
      rw [← map_mul,ev y hy,ev y hy]
      have allv (u) (hu : u ∈ O ρ v) : coeff u (g*x) = coeff u x := by
        induction hu using Submodule.span_induction with
        | mem _ h => obtain ⟨r,rfl⟩ := h; simpa only [F,coeff,map_mul,mul_apply_eq_comp] using ga g hg (x*r)
        | zero => simp [coeff]
        | add _ _ _ _ h i => simp only [coeff,map_add] at h i ⊢; rw [h,i]
        | smul _ _ _ h => simp only [coeff,map_smul] at h ⊢; rw [h]
      exact allv y (sv hy)
    · intro n; have ny : y ≠ 0 := fun e => n (by rw [e,map_zero])
      rw [← image y hy,irr y hy ny,image w mw]
  · intro z; refine ⟨ord z,?_⟩; intro f hf; obtain ⟨y,hy,rfl⟩ := rep f hf
    obtain ⟨g,hg⟩ := sur z.val
    rw [← hg,← transD y hy,sc z g hg y hy,map_smul]
  · intro n r c e h
    have eq : (∑ i, c i • ρ (r i) w) = e • w := by
      apply sub_eq_zero.mp
      have q := liftR ((∑ i, c i • ρ (r i)) - e • LinearMap.id) (by
        intro U s y hy; simp only [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply]
        exact U.sub_mem (U.sum_mem fun i _ => U.smul_mem _ (s _ _ hy)) (U.smul_mem _ hy)) (by
        intro x; simp only [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_sum,map_smul,smul_eq_mul]
        exact sub_eq_zero.mpr (by simpa only [F,coeff,map_mul,mul_apply_eq_comp] using h x))
      simpa only [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply] using q
    refine ⟨eq,?_⟩; intro x; obtain ⟨x,rfl⟩ := sur x
    simp only [← map_mul p,ev w mw,coeff,map_mul ρ,mul_apply_eq_comp]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fun u => ℓ (ρ x u)) eq
  · intro Y _ μ u h f hf x; obtain ⟨y,hy,rfl⟩ := rep f hf; obtain ⟨x,rfl⟩ := sur x
    simp only [← map_mul p,ev y hy,coeff,map_mul ρ,mul_apply_eq_comp]
    exact cusp ρ ℓ v Y μ u h _ (sv (st ρ w x y hy))
