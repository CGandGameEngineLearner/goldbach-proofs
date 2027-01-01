import Mathlib
open Polynomial
theorem Conjectures.LanglandsBridges.V3TraceRationalCechVertexLifts : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] (q : ℕ) (G : Type) [Group G]
      (F : G →* G) (A B : Subgroup G) (n r : ℕ) (σ : Equiv.Perm (Fin n))
      (π : G →* Multiplicative (Fin n → K)) (N : ℕ → Subgroup G)
      (I : ℕ → Type) (U V : ∀ i, Set (I i))
      (t : ∀ i, N i →* Multiplicative (I i →₀ K)),
    let c := fun (i : ℕ) (g : N i) => (t i g).toAdd
    let fixed := fun x : Fin n → K => ∀ j, x (σ j) = x j ^ q
    let vert := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : K) else 0
    1 < q → Function.Surjective π →
    (∀ g j, (π (F g)).toAdd (σ j) = (π g).toAdd j ^ q) →
    A ≤ π.ker → B ≤ π.ker → (∀ g ∈ A, F g ∈ A) → (∀ g ∈ B, F g ∈ B) →
    N 0 = π.ker → N r = ⊥ → Antitone N →
    (∀ i, i < r → ∀ g : G, ∀ h ∈ N i, g*h*g⁻¹*h⁻¹ ∈ N (i+1)) →
    (∀ i, i < r → ∀ g : N i, (c i g = 0 ↔ g.val ∈ N (i+1))) →
    (∀ i, i < r → ∀ g : N i, ∃ h : N i, h.val = F g.val ∧ ∀ j, c i h j = (c i g j)^q) →
    (∀ i, i < r → U i ∪ V i = Set.univ) →
    (∀ i, i < r → ∀ x : I i →₀ K,
      ((∃ g : N i, g.val ∈ A ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ U i) ∧
      ((∃ g : N i, g.val ∈ B ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ V i)) →
    (∀ x, fixed x → ∃ g : G, F g = g ∧ (π g).toAdd = x) ∧
    (∀ g h : G, F g = g → F h = h →
      (π g = π h ↔ ∃ a ∈ A, ∃ b ∈ B, F a = a ∧ F b = b ∧ g = a*h*b⁻¹)) ∧
    ∀ S : Finset (Fin n), S.image σ = S → ∃ g : G, F g = g ∧ (π g).toAdd = vert S) := by
  classical
  intro K _ _ q G _ F A B n r σ π N I U V t c fixed vert hq sur hf ha hb fa fb n0 nr anti comm ker fro cov supp
  have qp : q ≠ 0 := by omega
  have root (z : K) : ∃ w : K, w^q - w = z ∧ (z = 0 → w = 0) := by
    by_cases e : z = 0
    · exact ⟨0, by simp [qp,e],fun _ => rfl⟩
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (X^q-X-C z) (by
      intro h
      have d : (X^q-X-C z).natDegree = 0 := by rw [natDegree, h]; rfl
      rw [natDegree_sub_C,natDegree_sub_eq_left_of_natDegree_lt (by simp [hq]),natDegree_X_pow] at d
      contradiction)
    exact ⟨w,by simpa [IsRoot.def,sub_eq_zero] using hw,fun h => (e h).elim⟩
  choose f fe fz using root
  have repair (H : Subgroup G) (D : ∀ i, Set (I i))
      (hs : ∀ i, i < r → ∀ x : I i →₀ K,
        (∃ g : N i, g.val ∈ H ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ D i)
      (fh : ∀ g ∈ H, F g ∈ H)
      (i : ℕ) (hi : i ≤ r) (g : G) (eg : g⁻¹ * F g ∈ N i) (eh : g⁻¹ * F g ∈ H) :
      ∃ u ∈ H, u ∈ N i ∧ F (g*u) = g*u := by
    induction hi using Nat.decreasingInduction generalizing g with
    | self =>
      rw [nr,Subgroup.mem_bot, inv_mul_eq_one] at eg
      exact ⟨1,H.one_mem,(N r).one_mem,by simp [← eg]⟩
    | of_succ i hi ih =>
      let e : N i := ⟨_,eg⟩
      let x := (c i e).mapRange (fun z => f (-z)) (by simp [fz 0 rfl])
      have hx : (x.support : Set (I i)) ⊆ D i :=
        fun j hj => (hs i hi _).mp ⟨e,eh,rfl⟩ (Finsupp.support_mapRange hj)
      obtain ⟨u,hu,eu⟩ := (hs i hi x).mpr hx
      obtain ⟨v,hv,ev⟩ := fro i hi u
      have eq : (g*u.val)⁻¹ * F (g*u.val) = (u⁻¹*e*v).val := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv,e,hv,map_mul,mul_inv_rev,mul_assoc]
      have hnext : (g*u.val)⁻¹ * F (g*u.val) ∈ N (i+1) := by
        rw [eq,← ker i hi]
        ext j
        change (t i (u⁻¹*e*v)).toAdd j = 0
        simp only [map_mul,map_inv,
          Finsupp.add_apply,Finsupp.neg_apply]
        change -(c i u j) + c i e j + c i v j = 0
        rw [ev,eu]
        simp only [x,Finsupp.mapRange_apply]
        linear_combination fe (-(c i e j))
      obtain ⟨w,hw,hn,he⟩ := ih _ hnext (by
        rw [eq,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,hv]
        exact H.mul_mem (H.mul_mem (H.inv_mem hu) eh) (fh _ hu))
      exact ⟨u.val*w,H.mul_mem hu hw,(N i).mul_mem u.property (anti (Nat.le_succ _) hn),by rwa [← mul_assoc]⟩
  have splitX (i : ℕ) (hi : i < r) (x : I i →₀ K) :
      ∃ a b : N i, a.val ∈ A ∧ b.val ∈ B ∧ c i a = x.filter (· ∈ U i) ∧
        c i b = x.filter (· ∉ U i) ∧ c i a + c i b = x := by
    obtain ⟨a,ha',ea⟩ := (supp i hi (x.filter (· ∈ U i))).1.mpr (by
      intro j hj; simp only [Finset.mem_coe,Finsupp.support_filter,Finset.mem_filter] at hj; exact hj.2)
    obtain ⟨b,hb',eb⟩ := (supp i hi (x.filter (· ∉ U i))).2.mpr (by
      intro j hj
      have h : j ∈ U i ∪ V i := by rw [cov i hi]; trivial
      simp only [Finset.mem_coe,Finsupp.support_filter,Finset.mem_filter] at hj
      exact h.resolve_left hj.2)
    refine ⟨a,b,ha',hb',ea,eb,?_⟩
    rw [ea,eb]
    ext j
    by_cases e : j ∈ U i <;> simp [Finsupp.filter_apply,e]
  have lift (x) (fx : fixed x) : ∃ g : G, F g = g ∧ (π g).toAdd = x := by
    obtain ⟨g,hg⟩ := sur (Multiplicative.ofAdd x)
    have e : π (F g) = π g := by
      apply Multiplicative.toAdd.injective
      funext j
      obtain ⟨l,rfl⟩ := σ.surjective j
      rw [hf,hg]; exact (fx l).symm
    obtain ⟨u,_,hu,eq⟩ := repair ⊤ (fun _ => Set.univ) (by
      intro i hi y
      obtain ⟨a,b,_,_,_,_,h⟩ := splitX i hi y
      exact ⟨fun _ => Set.subset_univ _,fun _ => ⟨a*b,trivial,by unfold c at *; rw [map_mul]; exact h⟩⟩)
      (fun _ _ => trivial) 0 (Nat.zero_le _) g (by rw [n0,MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]) (by trivial)
    rw [n0,MonoidHom.mem_ker] at hu
    exact ⟨g*u,eq,by rw [map_mul,hu,mul_one,hg];rfl⟩
  have correct (H : Subgroup G) (D : ∀ i, Set (I i))
      (hs : ∀ i, i < r → ∀ x : I i →₀ K,
        (∃ g : N i, g.val ∈ H ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ D i)
      (fh : ∀ g ∈ H, F g ∈ H) (i) (hi : i < r) (a : N i) (ha' : a.val ∈ H)
      (fix : ∀ j, (c i a j)^q = c i a j) :
      ∃ b : N i, b.val ∈ H ∧ F b.val = b.val ∧ c i b = c i a := by
    obtain ⟨v,hv,ev⟩ := fro i hi a
    have eq : a.val⁻¹ * F a.val ∈ N (i+1) := by
      rw [← hv,← Subgroup.coe_inv,← Subgroup.coe_mul,← ker i hi]
      have he : c i v = c i a := Finsupp.ext fun j => (ev j).trans (fix j)
      unfold c at he ⊢
      rw [map_mul,map_inv,show t i v = t i a from Multiplicative.toAdd.injective he,inv_mul_cancel]
      rfl
    obtain ⟨u,hu,hn,h⟩ := repair H D hs fh _ hi a.val eq (H.mul_mem (H.inv_mem ha') (fh _ ha'))
    let w : N i := ⟨u,anti (Nat.le_succ _) hn⟩
    have hw := (ker i hi w).mpr hn
    refine ⟨a*w,H.mul_mem ha' hu,h,?_⟩
    unfold c at hw ⊢
    rw [map_mul,show t i w = 1 from Multiplicative.toAdd.injective hw,mul_one]
  refine ⟨lift,?_,?_⟩
  · intro g h fg fhh
    constructor
    · intro e
      have aux (i : ℕ) (hi : i ≤ r) (y : G) (fy : F y = y) (hy : y*h⁻¹ ∈ N i) :
          ∃ a ∈ A, ∃ b ∈ B, F a = a ∧ F b = b ∧ y = a*h*b⁻¹ := by
        induction hi using Nat.decreasingInduction generalizing y with
        | self =>
          rw [nr,Subgroup.mem_bot,mul_inv_eq_one] at hy
          exact ⟨1,A.one_mem,1,B.one_mem,map_one _,map_one _,by simp [hy]⟩
        | of_succ i hi ih =>
          let z : N i := ⟨_,hy⟩
          obtain ⟨v,hv,ev⟩ := fro i hi z
          have vz : v = z := Subtype.ext (by simpa [z,fy,fhh] using hv)
          subst v
          obtain ⟨a,b,ma,mb,ea,eb,es⟩ := splitX i hi (c i z)
          obtain ⟨s,ms,fs,cs⟩ := correct A U (fun l hl x => (supp l hl x).1) fa i hi a ma (by
            intro j; rw [ea]; by_cases e : j ∈ U i <;> simp [Finsupp.filter_apply,e,qp,← ev j])
          obtain ⟨w,mw,fw,cw⟩ := correct B V (fun l hl x => (supp l hl x).2) fb i hi b mb (by
            intro j; rw [eb]; by_cases e : j ∈ U i <;> simp [Finsupp.filter_apply,e,qp,← ev j])
          have hn : (s⁻¹*z*w⁻¹).val ∈ N (i+1) := by
            rw [← ker i hi]
            unfold c
            simp only [map_mul,map_inv]
            change -c i s + c i z + -c i w = 0
            rw [cs,cw,← es]; abel
          have he : s.val⁻¹*y*w.val⁻¹*h⁻¹ ∈ N (i+1) := by
            convert (N _).mul_mem hn ((N _).inv_mem (comm i hi h w.val w.property)) using 1
            simp only [Subgroup.coe_mul,Subgroup.coe_inv,z]
            group
          obtain ⟨l,ml,d,md,fl,fd,eq⟩ := ih _ (by simp [fs,fy,fw]) he
          refine ⟨s.val*l,A.mul_mem ms ml,w.val⁻¹*d,B.mul_mem (B.inv_mem mw) md,
            by simp [fs,fl],by simp [fw,fd],?_⟩
          calc
            y = s.val * (s.val⁻¹*y*w.val⁻¹) * w.val := by group
            _ = _ := by rw [eq]; group
      exact aux 0 (Nat.zero_le _) g fg (by rw [n0,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
    rintro ⟨a,ma,b,mb,_,_,rfl⟩
    simp [show π a = 1 from ha ma,show π b = 1 from hb mb]
  intro S hs
  apply lift
  intro j
  have h : σ j ∈ S ↔ j ∈ S := by
    conv => lhs; rw [← hs]
    simp
  simp only [vert,h]
  split <;> simp [qp]
