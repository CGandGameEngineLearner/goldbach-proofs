import Mathlib

lemma proj271 {E : Type} [AddCommGroup E] [Module ℂ E]
    (P : E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E)
    (hp : ∀ x, x ≠ 0 → 0 < (P x x).re)
    (D : Submodule ℂ E) [FiniteDimensional ℂ D] (x : E) :
    ∃ d ∈ D, ∀ y ∈ D, P y (x-d) = 0 := by
  classical
  let b := Module.finBasis ℂ D
  let L (z : E) : D →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun y => P y.val z
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let T : D →ₗ[ℂ] (Fin (Module.finrank ℂ D) → ℂ) :=
    LinearMap.pi (fun i => (P (b i).val).domRestrict D)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have hL : L u.val = 0 := b.ext (fun i => congrFun hu i)
    have hz : P u.val u.val = 0 := DFunLike.congr_fun hL u
    apply Subtype.ext
    change u.val = 0
    by_contra hn
    simpa [hz] using hp _ hn
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=T) (by rw [Module.finrank_fin_fun])).mp hinj
  obtain ⟨d,hd⟩ := hsur (fun i => P (b i).val x)
  have hL : L d.val = L x := b.ext (fun i => congrFun hd i)
  refine ⟨d.val,d.property,?_⟩
  intro y hy
  rw [map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun hL (⟨y,hy⟩ : D)).symm

set_option maxHeartbeats 1000000 in
lemma avg271 {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
    (V : Submodule ℂ (G → ℂ)) (q : V →ₗ[ℂ] W)
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (a : G → ℝ) :
    let tr := fun g (f : G → ℂ) x => f (x*g)
    let fixed := fun (L : Subgroup G) (f : G → ℂ) => ∀ g ∈ L, tr g f = f
    (∀ g f, f ∈ V → tr g f ∈ V) →
    (∀ f ∈ V, ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ fixed L f) →
    (∀ g, 0 < a g) →
    (∀ g (x y u z : V), u.val = tr g x.val → z.val = tr g y.val →
      P u z = (a g : ℂ) * P x y) →
    (∀ g (x y : V), y.val = tr g x.val → q y = π g (q x)) →
    ∀ L : Subgroup G, IsCompact (L : Set G) → ∀ z : V, fixed L z.val →
      (∀ y : V, q y = 0 → fixed L y.val → P y z = 0) →
      ∀ y : V, q y = 0 → P y z = 0 := by
  classical
  intro tr fixed htr hfix ha hP hq L hL z hz horth y hy
  let F (g : G) : Module.End ℂ V :=
    { toFun := fun f => ⟨tr g f.val,htr g _ f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmul (g h : G) (v : V) : F g (F h v) = F (g*h) v := by
    apply Subtype.ext
    funext x
    exact congrArg v.val (mul_assoc x g h)
  have hone (v : V) : F 1 v = v := by
    apply Subtype.ext
    funext x
    exact congrArg v.val (mul_one x)
  let O := (fun g => F g y) '' (L : Set G)
  have hfin : O.Finite := by
    obtain ⟨K,ho,_,hk⟩ := hfix _ y.property
    let _ : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology_iff.mpr ho
    have hs := (hL.image (QuotientGroup.continuous_mk (N := K))).finite_of_discrete
    refine (hs.image (fun t => F t.out y)).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨(g : G ⧸ K),⟨g,hg,rfl⟩,?_⟩
    let h := (g : G ⧸ K).out
    have hkg : h⁻¹*g ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    have hhy : F (h⁻¹*g) y = y := Subtype.ext (hk _ hkg)
    change F h y = F g y
    calc
      _ = F h (F (h⁻¹*g) y) := congrArg (F h) hhy.symm
      _ = _ := by rw [hmul,mul_inv_cancel_left]
  let S := hfin.toFinset
  have hs (v : V) : v ∈ S ↔ ∃ g ∈ L, F g y = v := hfin.mem_toFinset
  have hne : S.Nonempty := ⟨y,(hs y).mpr ⟨1,L.one_mem,hone y⟩⟩
  have hact (g : G) (hg : g ∈ L) (v : V) (hv : v ∈ S) : F g v ∈ S := by
    obtain ⟨h,hh,rfl⟩ := (hs v).mp hv
    exact (hs _).mpr ⟨g*h,L.mul_mem hg hh,(hmul g h y).symm⟩
  let Y := ∑ v ∈ S, v
  have hY : fixed L Y.val := by
    intro g hg
    suffices F g Y = Y from congrArg Subtype.val this
    unfold Y
    rw [map_sum]
    refine Finset.sum_bij (fun v _ => F g v) (fun v hv => hact g hg v hv) ?_ ?_
      (fun _ _ => rfl)
    · intro u _ v _ he
      have h := congrArg (F g⁻¹) he
      simpa only [hmul,inv_mul_cancel,hone] using h
    · intro v hv
      exact ⟨F g⁻¹ v,hact _ (L.inv_mem hg) v hv,by rw [hmul,mul_inv_cancel,hone]⟩
  have hqY : q Y = 0 := by
    unfold Y
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨g,_,rfl⟩ := (hs v).mp hv
    rw [hq g y (F g y) rfl,hy,map_zero]
  have hpY := horth Y hqY hY
  choose! g hg he using (fun v => (hs v).mp)
  have ht : (↑(∑ v ∈ S, a (g v)) : ℂ) * P y z = 0 := by
    rw [← hpY]
    unfold Y
    rw [map_sum,LinearMap.sum_apply,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    exact (hP (g v) y z v z (congrArg Subtype.val (he v hv).symm) (hz _ (hg v hv)).symm).symm
  have hp : 0 < ∑ v ∈ S, a (g v) := Finset.sum_pos (fun _ _ => ha _) hne
  exact (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')

private lemma end271 {G W I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
    (V C : Submodule ℂ (G → ℂ)) (q : V →ₗ[ℂ] W)
    (v : W) (J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (s : W →ₗ[ℂ] V) :
    let tr := fun g (f : G → ℂ) x => f (x*g)
    let fixed := fun (L : Subgroup G) (f : G → ℂ) => ∀ g ∈ L, tr g f = f
    V ≤ C →
    (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range fun g => π g x) = ⊤) →
    v ≠ 0 → (∀ g ∈ J, π g v = v) →
    (∀ i, ∑ j, π (p i j) v = c i • v) →
    (∀ w, q (s w) = w) →
    (∀ g w, (s (π g w)).val = tr g (s w).val) →
    let A := LinearMap.range (V.subtype.comp s)
    A ≤ C ∧ (∀ f ∈ A, ∀ g, tr g f ∈ A) ∧
    (∀ f ∈ A, f ≠ 0 → Submodule.span ℂ (Set.range fun g => tr g f) = A) ∧
    (s v).val ≠ 0 ∧ fixed J (s v).val ∧
    (∀ i, ∑ j, tr (p i j) (s v).val = c i • (s v).val) := by
  intro tr fixed hVC hir hv hfix hsum hq hs A
  let L := V.subtype.comp s
  have he (g : G) (w : W) : L (π g w) = tr g (L w) := hs g w
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact hVC (s w).property
  · rintro _ ⟨w,rfl⟩ g
    exact ⟨π g w,hs g w⟩
  · rintro _ ⟨w,rfl⟩ hw
    have hne : w ≠ 0 := by
      intro h
      apply hw
      rw [h,map_zero]
    have h := congrArg (Submodule.map L) (hir w hne)
    rw [Submodule.map_span,Submodule.map_top,← Set.range_comp] at h
    change Submodule.span ℂ (Set.range fun g => tr g (L w)) = L.range
    simpa only [Function.comp_def,he] using h
  · intro h
    apply hv
    exact (hq v).symm.trans (by rw [show s v = 0 from Subtype.ext h,map_zero])
  · intro g hg
    rw [← hs,hfix g hg]
  · intro i
    have h := congrArg L (hsum i)
    rw [map_sum,map_smul] at h
    simp only [he] at h
    exact h

set_option maxHeartbeats 5000000 in

theorem Conjectures.LanglandsBridges.BridgeV2CuspidalQuotientSection : (by
  classical
  exact
    ∀ (G W I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
      (V C : Submodule ℂ (G → ℂ)) (q : V →ₗ[ℂ] W)
      (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (a : G → ℝ)
      (v : W) (J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ),
    let tr := fun g (f : G → ℂ) x => f (x*g)
    let fixed := fun (L : Subgroup G) (f : G → ℂ) => ∀ g ∈ L, tr g f = f
    V ≤ C → (∀ g f, f ∈ V → tr g f ∈ V) →
    (∀ f ∈ V, ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ fixed L f) →
    (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
      ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
        ∀ f, Iff (f ∈ D) (f ∈ V ∧ fixed L f)) →
    (∀ x : V, x ≠ 0 → 0 < (P x x).re) →
    (∀ x y, P x y = star (P y x)) →
    (∀ g, 0 < a g) →
    (∀ g (x y u z : V), u.val = tr g x.val → z.val = tr g y.val →
      P u z = (a g : ℂ) * P x y) →
    Function.Surjective q →
    (∀ g (x y : V), y.val = tr g x.val → q y = π g (q x)) →
    (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range fun g => π g x) = ⊤) →
    v ≠ 0 → (∀ g ∈ J, π g v = v) →
    (∀ i, ∑ j, π (p i j) v = c i • v) →
    ∃ s : W →ₗ[ℂ] V,
      (∀ w, q (s w) = w) ∧
      (∀ w x, q x = 0 → P x (s w) = 0) ∧
      (∀ g w, (s (π g w)).val = tr g (s w).val) ∧
      let A := LinearMap.range (V.subtype.comp s)
      A ≤ C ∧ (∀ f ∈ A, ∀ g, tr g f ∈ A) ∧
      (∀ f ∈ A, f ≠ 0 → Submodule.span ℂ (Set.range fun g => tr g f) = A) ∧
      (s v).val ≠ 0 ∧ fixed J (s v).val ∧
      (∀ i, ∑ j, tr (p i j) (s v).val = c i • (s v).val)) := by
  classical
  intro G W I _ _ _ _ _ π V C q P a v J n p c tr fixed hC ht hf hD hp hs ha hP hq he hir hv hj hc
  have ex (w : W) : ∃ z : V, q z = w ∧ ∀ y : V, q y = 0 → P y z = 0 := by
    obtain ⟨x,rfl⟩ := hq w
    obtain ⟨L,ho,hk,hx⟩ := hf x.val x.property
    obtain ⟨D,hfd,hd⟩ := hD L ho hk
    let S := D.comap V.subtype ⊓ LinearMap.ker q
    let i : S →ₗ[ℂ] D := (V.subtype.comp S.subtype).codRestrict D (fun y => y.property.1)
    haveI : FiniteDimensional ℂ S := FiniteDimensional.of_injective i
      (fun _ _ heq => Subtype.ext (Subtype.ext (congrArg (fun t : D => t.val) heq)))
    obtain ⟨d,hdm,hdp⟩ := proj271 P hp S x
    have hdq : q d = 0 := hdm.2
    refine ⟨x-d, by rw [map_sub,hdq,sub_zero],?_⟩
    apply avg271 π V q P a ht hf ha hP he L hk
    · have hdf := ((hd d.val).mp hdm.1).2
      intro g hg
      change tr g x.val - tr g d.val = x.val - d.val
      rw [hx g hg,hdf g hg]
    · intro y hy hfy
      exact hdp _ ⟨(hd y.val).mpr ⟨y.property,hfy⟩,hy⟩
  choose r hqr hpr using ex
  have uniq (w : W) (z : V) (h : q z = w) (hz : ∀ y : V, q y = 0 → P y z = 0) : r w = z := by
    by_contra hne
    have H := hp _ (sub_ne_zero.mpr hne)
    have eq : q (r w - z) = 0 := by rw [map_sub,hqr,h,sub_self]
    rw [map_sub,hpr _ _ eq,hz _ eq,sub_zero,Complex.zero_re] at H
    exact lt_irrefl _ H
  let s : W →ₗ[ℂ] V := {
    toFun := r
    map_add' := by
      intro x y
      apply uniq
      · rw [map_add,hqr,hqr]
      · intro u hu
        rw [map_add,hpr _ _ hu,hpr _ _ hu,zero_add]
    map_smul' := by
      intro k x
      change r (k • x) = k • r x
      apply uniq
      · rw [map_smul,hqr]
      · intro u hu
        rw [map_smul,hpr _ _ hu,smul_zero] }
  have seq (g : G) (w : W) : (s (π g w)).val = tr g (s w).val := by
    let z : V := ⟨_,ht g (r w).val (r w).property⟩
    suffices H : r (π g w) = z from congrArg Subtype.val H
    apply uniq
    · rw [he g (r w) z rfl,hqr]
    · intro y hy
      let u : V := ⟨_,ht g⁻¹ y.val y.property⟩
      have hu : q u = 0 := by rw [he g⁻¹ y u rfl,hy,map_zero]
      have hu' : y.val = tr g u.val := by
        funext t
        change y.val t = y.val (t*g*g⁻¹)
        rw [mul_inv_cancel_right]
      rw [hP g u (r w) y z hu' rfl,hpr _ _ hu,mul_zero]
  exact ⟨s,hqr,hpr,seq,end271 π V C q v J n p c s hC hir hv hj hc hqr seq⟩
