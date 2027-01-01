import Mathlib
import Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection

private theorem avgFam {H V : Type} [Group H] [TopologicalSpace H] [CompactSpace H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (hs : ∀ z : V, IsLocallyConstant (fun k => ρ k z)) (T : Finset V) :
    ∃ (m : ℕ) (r : Fin m → H), (∃ i, r i = 1) ∧
    ∀ x ∈ T, ∀ h, ρ h (∑ i, ρ (r i) x) = ∑ i, ρ (r i) x := by
  classical
  let F : LocallyConstant H (↥T → V) := LocallyConstant.unflip fun x => ⟨_, hs x.val⟩
  let O := Set.range F
  letI : Fintype ↥O := F.range_finite.fintype
  let one : ↥O := ⟨F 1,1,rfl⟩
  choose R hR using (fun u : ↥O => (show ∃ k, F k = u.val from u.property))
  let r (u : ↥O) := if u = one then (1 : H) else R u
  have hr u : F (r u) = u.val := by unfold r;split;subst u;rfl;exact hR _
  let e := Fintype.equivFin ↥O
  refine ⟨_,fun i => r (e.symm i), ⟨e one,by simp [r]⟩,?_⟩
  intro x hx h
  rw [show (∑ i, ρ (r (e.symm i)) x) = ∑ u : ↥O, ρ (r u) x from
    Equiv.sum_comp e.symm (fun u => ρ (r u) x)]
  let p (a : H) (u : ↥O) : ↥O := ⟨F (a * r u), _, rfl⟩
  have hp (a : H) (u : ↥O) (t : ↥T) : (p a u).val t = ρ a (u.val t) := by
    change ρ (a * r u) t.val = _
    rw [map_mul, Module.End.mul_apply, ← hr u]
    rfl
  have hi (a : H) (u : ↥O) : p a⁻¹ (p a u) = u := by
    apply Subtype.ext
    funext t
    rw [hp, hp, Representation.inv_self_apply]
  let E : ↥O ≃ ↥O := ⟨p h, p h⁻¹, hi h, fun u => by simpa using hi h⁻¹ u⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp E (fun u => ρ (r u) x))
  intro u _
  let t : ↥T := ⟨x,hx⟩
  change ρ h (F (r u) t) = F (r (p h u)) t
  rw [hr, hr, hp]

private theorem locDet {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F)
    (ϖ : Fˣ) (ψ : F → ℂˣ)
    (hun : ∀ x : Fˣ, ∃! a : ℤ, ((x * ϖ ^ (-a) : Fˣ) : F) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Fˣ) : F) ∈ O)
    (hv : ∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a)
    (hψ : ∀ x, (∀ t ∈ O, ψ (x*t) = 1) ↔ x ∈ O)
    (W : TW.G F n → ℂ)
    (hl : ∀ u, TW.N u → ∀ g, W (u * g) = (TW.θ ψ u : ℂ) * W g)
    (hr : ∀ k, TW.K O k → ∀ g, W (g*k) = W g)
    (hsum : ∀ a : Fin n → ℤ, Antitone a → ∃ (m : ℕ) (k : Fin m → TW.G F n),
      (∀ i, TW.K O (k i)) ∧ (∃ i, k i = 1) ∧ (∑ i, W (k i * TW.D ϖ a)) = 0) :
    ∀ g, W g = 0 := by
  refine TW.detZero O ϖ ψ W hψ hl hr (TW.iwa O ϖ hun)
    (TW.dom O ϖ ψ hv hψ W hl hr) hsum TW.score ?_
  intro a b ha hb u k l hu hk hl' he
  obtain ⟨hbound,heq⟩ := TW.bound O ϖ hv a b ha u k l hu hk hl' he
  by_cases e : b = a
  · exact Or.inr ⟨e,heq e⟩
  exact Or.inl (TW.decrease a b hb (TW.total O ϖ hv a b u k l hu hk hl' he) hbound e)
set_option maxHeartbeats 5000000 in

theorem Conjectures.LanglandsBridges.V4SlAdelicWhittakerImageAtTwistedLevel : (by
  classical
  exact
    ∀ (I : Type) [DecidableEq I] (F : I → Type) [∀ i, Field (F i)]
      (O : ∀ i, ValuationSubring (F i)) (ϖ : ∀ i, (F i)ˣ) (n : ℕ)
      (U : Set I) (v₀ : I) (ζ : (F v₀)ˣ →* ℂˣ) (ψ : ∀ i, F i → ℂˣ)
      (V W : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      [AddCommGroup W] [Module ℂ W],
    let G := fun i : I => (Matrix (Fin n) (Fin n) (F i))ˣ
    ∀ [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
      (K : ∀ i, Subgroup (G i)),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let χ := fun a : A => ζ (Units.map
      (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) (F v₀) →* F v₀) (a v₀))
    let N := fun (i : I) (u : G i) => (∀ a b, b < a → u.val a b = 0) ∧ ∀ a, u.val a a = 1
    let θ := fun (i : I) (u : G i) => ψ i (∑ a : Fin n, ∑ b : Fin n,
      if a.val + 1 = b.val then u.val a b else 0)
    let level := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    ∀ (π : Representation ℂ A V) (L : V →ₗ[ℂ] W),
      2 ≤ n → (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ i ∈ U, ∀ k : G i, k ∈ K i ↔ ∀ a b, k.val a b ∈ O i ∧ (k⁻¹).val a b ∈ O i) →
      (∀ i ∈ U, ∀ x : (F i)ˣ, ∃! a : ℤ, ((x * ϖ i ^ (-a) : (F i)ˣ) : F i) ∈ O i ∧
        (((x * ϖ i ^ (-a))⁻¹ : (F i)ˣ) : F i) ∈ O i) →
      (∀ i ∈ U, ∀ a : ℤ, ((ϖ i ^ a : (F i)ˣ) : F i) ∈ O i ↔ 0 ≤ a) →
      (∀ i ∈ U, ∀ x y, ψ i (x+y) = ψ i x * ψ i y) →
      (∀ i ∈ U, ∀ x, (∀ t ∈ O i, ψ i (x*t) = 1) ↔ x ∈ O i) →
      IsLocallyConstant χ → (∀ x, IsLocallyConstant (fun a => π a x)) →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) →
      (∀ i ∈ U, ∃ x : V, x ≠ 0 ∧ ∀ k ∈ K i, (χ (loc i k) : ℂ) • π (loc i k) x = x) →
      (∀ i ∈ U, ∀ u : G i, N i u → ∀ x, L (π (loc i u) x) = (θ i u : ℂ) • L x) →
      ∀ J : Subgroup A, IsCompact (J : Set A) → (∀ a ∈ J, ∀ i ∈ U, a i = 1) →
      ∀ x : V, (∀ a ∈ J, π a x = x) →
      ∃ y : V, L y = L x ∧ (∀ a ∈ J, π a y = y) ∧
        ∀ a : A, level a → (χ a : ℂ) • π a y = y) := by
  classical
  intro I _ F _ O ϖ n U v₀ ζ ψ V W _ _ _ _ _ G _ _ K A loc χ N θ level π L hn hK hko hun hv hadd hψ hχ hs hirr hloc hL J cJ off x xfix
  let ρ : Representation ℂ A V :=
    { toFun := fun a => (χ a : ℂ) • π a
      map_one' := by
        have : χ 1 = 1 := by unfold χ; change ζ (Units.map _ 1) = 1; simp
        simp [this]
      map_mul' := by
        intro a b
        have : χ (a*b) = χ a * χ b := by
          unfold χ
          rw [show (a*b) v₀ = a v₀ * b v₀ from rfl,map_mul,map_mul]
        ext v
        simp only [this,map_mul,Units.val_mul,LinearMap.smul_apply,Module.End.mul_apply,map_smul,mul_smul,smul_comm (χ b : ℂ) (χ a : ℂ)] }
  have rr (a : A) (v : V) : ρ a v = (χ a : ℂ) • π a v := rfl
  have rs (v : V) : IsLocallyConstant (fun a => ρ a v) := by
    exact hχ.comp₂ (hs v) (fun z y => (z : ℂˣ).val • y)
  have ri (v : V) (ne : v ≠ 0) : Submodule.span ℂ (Set.range fun a => ρ a v) = ⊤ := by
    apply top_unique
    rw [← hirr v ne]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have he : π a v = (χ a : ℂ)⁻¹ • ρ a v := by rw [rr,inv_smul_smul₀ (χ a).ne_zero]
    change π a v ∈ _
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  obtain ⟨w,wn,wf⟩ := (Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector
    I G K U V ρ hK rs ri).mp (by
      intro i hi
      obtain ⟨y,hy,hyf⟩ := hloc i hi
      refine ⟨y,hy,?_⟩
      intro k hk
      rw [rr]
      convert hyf k hk using 1 <;> congr! 5 <;> apply Subsingleton.elim)
  let Z : Submodule ℂ V :=
    ⟨⟨⟨{y | (∀ a ∈ J, π a y = y) ∧ ∀ a : A, level a → ρ a y = y}, by
        rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        exact ⟨fun a ha => by rw [map_add,hx a ha,hy a ha],
          fun a ha => by rw [map_add,hx' a ha,hy' a ha]⟩⟩,
      ⟨fun _ _ => map_zero _,fun _ _ => map_zero _⟩⟩, by
        rintro c x ⟨hx,hx'⟩
        exact ⟨fun a ha => by rw [map_smul,hx a ha],fun a ha => by rw [map_smul,hx' a ha]⟩⟩
  suffices L x ∈ Z.map L by
    obtain ⟨y,hy,e⟩ := this
    exact ⟨y,e,hy.1,fun a ha => (rr a y).symm.trans (hy.2 a ha)⟩
  by_contra h
  obtain ⟨q,qne,ker⟩ := Submodule.exists_le_ker_of_notMem h
  let l := q.comp L
  have ss (i : I) (z : G i) : loc i z i = z := RestrictedProduct.mulSingle_eq_same K i z
  have sn (i j : I) (z : G i) (h : j ≠ i) : loc i z j = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne K z h
  have ml (i : I) (u v : G i) : loc i (u*v) = loc i u * loc i v :=
    map_mul (RestrictedProduct.mulSingleMonoidHom K i) u v
  have central (b : A) i (d : b i = 1) (g : G i) : b * loc i g = loc i g * b := by
    apply RestrictedProduct.ext
    intro j
    change b j * loc i g j = loc i g j * b j
    by_cases e : j = i
    · subst j;rw [d,one_mul,mul_one]
    rw [sn i j g e,mul_one,one_mul]
  have jcomm (b a : A) (e : b * a = a * b) (z : V) :
      π b (ρ a z) = ρ a (π b z) := by
    rw [rr,rr,map_smul,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,e]
  have ev (a : A) (b : A) (e : a*b=b*a) (z : V) : ρ a (ρ b z) = ρ b (ρ a z) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,e]
  have van (T : Finset I) (a : A) (ha : ∀ i ∈ U, i ∉ T → a i ∈ K i)
      (out : ∀ i ∉ U, a i = 1) (z : V) (hz : z ∈ Z) : l (ρ a z) = 0 := by
    induction T using Finset.induction_on generalizing a z with
    | empty =>
      rw [hz.2 a ⟨fun i hi => ha i hi (by simp),out⟩]
      exact ker (show L z ∈ Z.map L from ⟨z,hz,rfl⟩)
    | @insert i T hi ih =>
      by_cases iu : i ∈ U
      swap
      · exact ih a (fun j hj h => ha j hj (by simp [h,show j ≠ i by rintro rfl;contradiction])) out z hz
      let b := a * (loc i (a i))⁻¹
      have bi : b i = 1 := by
        change a i * (loc i (a i) i)⁻¹ = 1
        rw [ss,mul_inv_cancel]
      have bj j (ne : j ≠ i) : b j = a j := by
        change a j * (loc i (a i) j)⁻¹ = _
        rw [sn _ _ _ ne,inv_one,mul_one]
      have bh (j : I) (ju : j ∈ U) (jt : j ∉ T) : b j ∈ K j := by
        by_cases ne : j = i
        · subst j;rw [bi];exact (K i).one_mem
        rw [bj j ne]
        exact ha j ju (by simp [ne,jt])
      have bo (j : I) (ju : j ∉ U) : b j = 1 := (bj j (by rintro rfl;contradiction)).trans (out j ju)
      have lev (k : G i) (hk : k ∈ K i) : level (loc i k) := by
        constructor
        · intro j _
          by_cases h : j = i
          · subst j;rw [ss];exact hk
          rw [sn i j k h];exact (K j).one_mem
        · intro j h;exact sn i j k (by rintro rfl;contradiction)
      let W' (g : G i) := l (ρ b (ρ (loc i g) z))
      have hl (u : G i) (hu : TW.N u) (g : G i) :
          W' (u*g) = (TW.θ (ψ i) u : ℂ) * W' g := by
        have hu' : χ (loc i u) = 1 := by
          unfold χ
          suffices Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) (F v₀) →* F v₀)
              (loc i u v₀) = 1 by rw [this,map_one]
          by_cases e : v₀ = i
          · subst v₀
            rw [ss]
            apply Units.ext
            change u.val.det = 1
            have ht : u.val.IsUpperTriangular := fun {_ _} hij => hu.1 _ _ hij
            rw [Matrix.det_of_isUpperTriangular ht]
            simp [hu.2]
          rw [sn _ _ _ e,map_one]
        unfold W'
        rw [ml,map_mul ρ (loc i u),Module.End.mul_apply,ev b _ (central b i bi u),rr (loc i u),hu',Units.val_one,one_smul]
        change q (L (π (loc i u) _)) = _
        rw [hL i iu u hu,map_smul,smul_eq_mul]
        rfl
      have hr (k : G i) (hk : TW.K (O i) k) (g : G i) : W' (g*k) = W' g := by
        unfold W'
        rw [ml,map_mul ρ (loc i g),Module.End.mul_apply,hz.2 _ (lev k ((hko i iu k).mpr hk))]
      have az : a = b * loc i (a i) := by simp [b]
      suffices ∀ g, W' g = 0 by
        have hh := this (a i)
        unfold W' at hh
        rw [← Module.End.mul_apply,← map_mul,← az] at hh
        exact hh
      apply locDet (O i) (ϖ i) (ψ i) (hun i iu) (hv i iu) (hψ i iu) W' hl hr
      intro d _
      let y := ρ (loc i (TW.D (ϖ i) d)) z
      letI : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i).2
      let f : K i →* A := (RestrictedProduct.mulSingleMonoidHom K i).comp (K i).subtype
      have hf : Continuous f := by
        let E : (∀ j, K j) → A :=
          RestrictedProduct.structureMap G (fun j => (K j : Set (G j))) Filter.cofinite
        have hE : Continuous E := RestrictedProduct.isEmbedding_structureMap.continuous
        have he : (⇑f) = E ∘ (fun t : K i => (Pi.mulSingle i t : ∀ j, K j)) := by
          funext k
          apply RestrictedProduct.ext
          intro j
          change loc i k.val j = ((Pi.mulSingle i k : ∀ j, K j) j).val
          by_cases hj : j = i
          · subst j;rw [ss, Pi.mulSingle_eq_same]
          · rw [sn _ _ _ hj, Pi.mulSingle_eq_of_ne hj];rfl
        rw [he]
        exact hE.comp (continuous_mulSingle (A := fun j => ↥(K j)) i)
      obtain ⟨m,r,⟨p,hp⟩,fix⟩ := avgFam (ρ.comp f) (fun t => (rs t).comp_continuous hf) {y}
      have fl (j) : f (r j) = loc i (r j).val := rfl
      let v := ∑ j, ρ (loc i (r j).val) y
      have vk (k : G i) (hk : k ∈ K i) : ρ (loc i k) v = v :=
        fix y (by simp) ⟨k,hk⟩
      have vz : v ∈ Z := by
        constructor
        · intro t ht
          unfold v y
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [jcomm t _ (central t i (off t ht i iu) _),jcomm t _ (central t i (off t ht i iu) _),hz.1 _ ht]
        intro t ht
        let c := t * (loc i (t i))⁻¹
        have ci : c i = 1 := by
          change t i * (loc i (t i) i)⁻¹ = 1
          rw [ss,mul_inv_cancel]
        have cl : level c := by
          have ll := lev _ (ht.1 _ iu)
          exact ⟨fun j hj => (K j).mul_mem (ht.1 j hj) ((K j).inv_mem (ll.1 j hj)),
            fun j hj => by change t j * (loc i (t i) j)⁻¹ = 1;rw [ht.2 j hj,ll.2 j hj,inv_one,mul_one]⟩
        have eq : t = c * loc i (t i) := by simp [c]
        rw [eq]
        rw [map_mul,Module.End.mul_apply,vk _ (ht.1 _ iu)]
        unfold v y
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [ev c _ (central c i ci _),ev c _ (central c i ci _),hz.2 _ cl]
      refine ⟨m,fun j => (r j).val,fun j => (hko _ iu _).mp (r j).property,⟨p,congrArg Subtype.val hp⟩,?_⟩
      have hh := ih b bh bo v vz
      unfold v at hh
      rw [map_sum,map_sum] at hh
      simp only [W',ml,map_mul,Module.End.mul_apply]
      exact hh
  obtain ⟨T,hT,xt⟩ := Submodule.mem_span_finite_of_mem_span
    (show x ∈ Submodule.span ℂ (Set.range fun g => ρ g w) by rw [ri _ wn];exact Submodule.mem_top)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp cJ
  obtain ⟨m,r,⟨p,_⟩,fix⟩ := avgFam (π.comp J.subtype)
    (fun v => (hs v).comp_continuous continuous_subtype_val) T
  let P : V →ₗ[ℂ] V := ∑ j, π (r j).val
  have pe (y : V) : P y = ∑ j, π (r j).val y := by simp [P,LinearMap.sum_apply]
  have pc (t : A) (ht : ∀ i ∉ U, t i = 1) (b : A) (hb : ∀ i ∈ U, b i = 1) :
      b*t=t*b := by
    apply RestrictedProduct.ext
    intro i
    change b i * t i = t i * b i
    by_cases e : i ∈ U
    · rw [hb i e,one_mul,mul_one]
    rw [ht i e,mul_one,one_mul]
  have pm (t : A) (ht : ∀ i ∉ U, t i = 1) (v : V) : P (ρ t v) = ρ t (P v) := by
    rw [pe,pe,map_sum]
    exact Finset.sum_congr rfl fun j _ => jcomm _ _ (pc t ht _ (off _ (r j).property)) _
  have sub : Submodule.span ℂ (T : Set V) ≤ LinearMap.ker (l.comp P) := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨g,rfl⟩ := hT hy
    let a : A := ⟨fun i => if i ∈ U then g i else 1,by
      filter_upwards [g.2] with i hi
      change (if i ∈ U then g i else 1) ∈ K i
      split
      · exact hi
      exact (K i).one_mem⟩
    let b := a⁻¹ * g
    have ao (i : I) (hu : i ∉ U) : a i = 1 := if_neg hu
    have bu (i : I) (hu : i ∈ U) : b i = 1 := by
      change (a i)⁻¹ * g i = 1
      rw [show a i = g i from if_pos hu,inv_mul_cancel]
    have pg : P (ρ g w) = ρ a (P (ρ b w)) := by
      rw [← pm a ao,← Module.End.mul_apply (ρ a) (ρ b),← map_mul,show a*b=g by simp [b]]
    have mem : P (ρ b w) ∈ Z := by
      constructor
      · intro t ht
        have hh : π t (P (ρ g w)) = P (ρ g w) := by
          rw [pe];exact fix _ hy ⟨t,ht⟩
        rw [pg,jcomm t a (pc a ao t (off t ht))] at hh
        simpa using congrArg (ρ a⁻¹) hh
      intro t ht
      rw [← pm t ht.2,ev t b (pc t ht.2 b bu).symm,wf _ ht.1 ht.2]
    have af : {i | a i ∉ K i}.Finite := Filter.eventually_cofinite.mp a.2
    change l (P (ρ g w)) = 0
    rw [pg]
    apply van af.toFinset a _ ao _ mem
    intro i _ ni
    exact of_not_not fun e => ni (af.mem_toFinset.mpr e)
  have final : l (P x) = 0 := sub xt
  rw [pe,map_sum] at final
  simp only [fun j => xfix _ (r j).property,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at final
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (show m ≠ 0 from ((Nat.zero_le p.val).trans_lt p.isLt).ne')) qne final
